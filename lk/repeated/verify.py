"""Verify the repeated primitive program and the main proof with its calls.

No pattern, extra theorem, Lean file or original proof template is read
from the caller. Only the two results derived here reach the body reader.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import check as C
from . import logic, publish
from .register_check import run, V

ROOT = Path(__file__).resolve().parents[1]


def verify_logical_program():
    """Check all the fragments used at a branch of a paired derivation.

    The two child sequents are the supplied inputs, exactly as with the
    two halves of an interval. The only cases without inputs are literals.
    """

    def execute(rows, inputs, target):
        done = [None]
        for op, *args in rows:
            n = {'eq': 0, 'id': 0, 'or': 1, 'w': 1, 'and': 2, 'ex': 1, 'all': 1}[op]
            values = [inputs[-j - 1] if j < 0 else done[j] for j in args[:n]] + args[n:]
            done.append(run(op, list(range(len(values))), values.__getitem__))
        C.need(done[-1] == target)

    x, s, t, u, v, z = map(V, range(300, 306))
    for equation in ((), (x, s, t)):
        def pair(a, b):
            side = [-C.eq(s, t)] if equation else []
            return tuple(sorted([*side, -a, b]))

        for tag in ('<', '=', 'R'):
            for sign in (-1, 1):
                f = sign * C.make(tag, x, u)
                a, b = (C.subst(f, x, s), C.subst(f, x, t)) if equation else (f, f)
                execute(logic.atomic(f, equation), [], pair(a, b))

        # Four independently named formulas, with the same side context.
        a, b, c, d = [C.make('R', q, z) for q in (u, v, s, t)]
        execute(logic.disjunction(a, b, c, d), [pair(a, c), pair(b, d)],
                pair(C.OR(a, b), C.OR(c, d)))

        # z is fresh for the context. Different bound names are permitted.
        b, d = C.make('R', u, s), C.make('R', v, t)
        premise = pair(C.subst(b, u, z), C.subst(d, v, z))
        execute(logic.quantifier(u, b, v, d, z), [premise],
                pair(C.make('E', u, b), C.make('E', v, d)))
    print('OK  paired identity, renaming and equality fragments', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('library', type=Path)
    parser.add_argument('--certs', type=Path, default=ROOT/'certs')
    parser.add_argument('--only', choices=('library', 'wphp', 'unbounded'))
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        verify_logical_program()
        publish.check(args.library/'steps.txt', args.library/'ports.json', work)
        if args.only == 'library':
            return
        tool = work/'verify'
        subprocess.run(['c++', '-std=c++17', '-O3', ROOT/'repeated/link.cpp', '-o', tool], check=True)
        for tag in ('wphp', 'unbounded'):
            if args.only and args.only != tag:
                continue
            cmd = [tool, work, args.certs/(tag + '.goal'), args.certs/(tag + '.lk')]
            if tag == 'wphp':
                cmd.append('--wphp')
            subprocess.run(cmd, check=True)
        print('OK  compressed replay of the repeated program and main proof.')


if __name__ == '__main__':
    main()
