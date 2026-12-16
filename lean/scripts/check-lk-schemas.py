"""Cross-check the Lean formulas against the LK trace without expanding D42.

Run with python3 scripts/check-lk-schemas.py from lean/ after building
BoundedPrimes and running python3 prove.py rules --emit in lk/.
This is a regression test, not a proof of either implementation.
"""
from pathlib import Path
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1]
LK = LEAN.parent / "lk"
sys.path.insert(0, str(LK))
import trace_check as T


def check_powers():
    """Check all the actual operator definitions by structural equality."""
    base = T.definitions["D0"]
    h, B, U, b, length = base.numbers
    common = h, B, U, b
    T.need(base.predicates == ("P1",), "growth input")
    power = h
    for d in range(42):
        prev = f"D{d}"
        left = T.fn(prev, *common, length, T.fn("P1"))
        right = T.fn(prev, *common, T.mul(power, length), left)
        body = T.call(right, *base.ports)
        T.need(T.definitions[f"D{d+1}"] == base._replace(body=body), f"recurrence {d+1}")
        power = T.mul(power, power)


def pattern(data, key):
    """Import the published pattern, retaining the six arithmetic parameters."""
    args = tuple(T.V(i) for i in range(4000, 4006))
    nodes = [None]
    for line in data.splitlines():
        op, *fields = line.split()
        if op == "a":
            value = args[int(fields[0])]
        elif op == "v":
            T.need(int(fields[0]) < 4000, "test parameter collision")
            value = T.V(int(fields[0]))
        else:
            xs = [nodes[abs(i)] * (1 if i > 0 else -1) for i in map(int, fields)]
            if op == "result":
                return args, xs[0]
            if op == "D":
                value = T.call(T.fn(key, *xs[:5]), *xs[5:])
            else:
                value = T.make(op, *xs)
        nodes.append(value)
    raise ValueError("no result")


def sample(data, depth, small):
    # Compress the exact square term and its matching operator together.
    key = f"answer{depth}"
    args, root = pattern(data, key)
    big = args[0]
    for _ in range(depth):
        big = T.mul(big, big)
    replacement = "v0" if small == 0 else "* v0 v0"

    def visit(k, env, n, neg=False):
        if k < 0:
            return visit(-k, env, n, not neg)
        if k == big:
            return replacement
        op, *xs = T.nodes[k]
        if op == "v":
            return env[k]
        if op == "E":
            x, body = xs
            return ("A " if neg else "E ") + visit(body, {**env, x: f"v{n}"}, n+1, neg)
        if op == "|":
            return ("& " if neg else "| ") + " ".join(visit(x, env, n, neg) for x in xs)
        if op == "fn":
            name, *params = xs
            if name in T.parameters:
                return env[name]
            if name == f"D{depth}":
                name = f"D{small}"
            return name, [visit(x, env, n) for x in params]
        if op == "call":
            fn, *ports = xs
            name, params = visit(fn, env, n)
            d = T.definitions[name]
            actual = params + [visit(x, env, n) for x in ports]
            scope = dict(zip(d.numbers + d.predicates + d.ports, actual, strict=True))
            return visit(d.body, scope, n, neg)
        return ("! " if neg else "") + " ".join([op] + [visit(x, env, n) for x in xs])

    env = {x: f"v{i}" for i, x in enumerate(args)}
    return ("A " * len(args) + visit(root, env, len(args))).split()


def main():
    patterns = T.replay(LK / "certs/rules.dag", LK / "certs")
    check_powers()
    lean = subprocess.check_output(["lake", "env", "lean", "--run", "scripts/LKSample.lean"],
                                   cwd=LEAN, text=True).splitlines()
    T.need(len(lean) == 2, "expected two Lean samples")
    for letter, depth in (("S", 17), ("G", 42)):
        for small, line in enumerate(lean):
            got = sample(patterns[letter], depth, small)
            T.need(got == line.split(), f"formula mismatch for {letter}, test depth {small}")
    print("All 42 compositions and both sample depths of both patterns agree.")


if __name__ == "__main__":
    main()
