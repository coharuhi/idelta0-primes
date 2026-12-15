"""Generate ordinary cuts as a tail, then relabel and share all imported streams at once."""
from geometry import assumptions, statement, read_goal
from pathlib import Path
from tempfile import TemporaryDirectory
import sys, subprocess, emit_lk, write as W


def join(last, path):
    order = []

    def visit(k):
        if k not in order:
            for dep in assumptions(k):
                visit(dep)
            order.append(k)
    visit(last)
    sys.setrecursionlimit(50000)
    with TemporaryDirectory() as d:
        target = str(Path(d) / 'assembly.lk')
        W.run(target)
        W.proofs = len(order)
        proofs = {}
        for i, k in enumerate(order, 1):
            raw = W.fact(read_goal(k), i)
            proofs[k] = W.apply(raw, *(proofs[dep] for dep in assumptions(k)))
            assert proofs[k].f == statement(k) and not proofs[k].ctx
        emit_lk.finish(target, proofs[last])
        inputs = [str(Path('certs') / (k + '.lk')) for k in order]
        subprocess.run(['./compact_large', target, str(path), *inputs], check=True)
        Path(path).with_suffix('.goal').write_bytes(Path(target).with_suffix('.goal').read_bytes())


if __name__ == '__main__':
    join(*sys.argv[1:])
