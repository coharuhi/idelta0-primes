"""Join the two streams by ordinary LK. Both projections are proved before end."""
import sys, shutil, tempfile
from pathlib import Path
import write as W, emit_lk, reuse

root = Path(__file__).resolve().parent


def read_goal(path):
    ids = [0]

    def remap(i):
        return ids[i] if i > 0 else -ids[-i]
    with path.open() as f:
        for row in f:
            op, *rest = row.split()
            args = list(map(int, rest))
            if op == 'goal':
                return remap(args[0])
            ids.append(W.V(args[0]) if op == 'v' else W.syntax(op, *map(remap, args)))
    raise ValueError('bad input goal')


def join(route, result):
    if result.exists():
        raise ValueError('choose a new destination')
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / 'tail.lk'
        # Syntax identifiers continue across a keep, proof identifiers restart.
        declarations = {b'0', b'1', b'v', b'+', b'*', b'=', b'<', b'R', b'|', b'E', b'S', b'G'}
        with route.open('rb') as src:
            offset = sum(row.partition(b' ')[0].strip() in declarations for row in src)
        W.run(str(path), offset=offset)
        W.proofs = 1
        statement = read_goal(route.with_suffix('.goal'))
        premise = W.fact(statement, 1)
        full = W.use(reuse.copy('implication'), premise)
        bounded, unbounded = W.split(full)
        print('conjunction', full.n, 'bound', bounded.n, 'unbounded', unbounded.n, flush=True)
        emit_lk.finish(str(path), unbounded)
        shutil.copyfile(path.with_suffix('.goal'), result.with_suffix('.goal'))
        with route.open('rb') as src, result.open('xb') as out:
            src.seek(-80, 2)
            line = src.read().splitlines()[-1]
            if not line.startswith(b'end '):
                raise ValueError('incomplete proof')
            remaining = src.tell() - len(line) - 1
            src.seek(0)
            while remaining:
                chunk = src.read(min(remaining, 1 << 20))
                if not chunk:
                    raise ValueError('truncated proof')
                remaining -= len(chunk)
                out.write(chunk)
            out.write(b'keep ' + line[4:] + b'\n')
            with path.open('rb') as f:
                shutil.copyfileobj(f, out, 1 << 20)


if __name__ == '__main__':
    sys.setrecursionlimit(50000)
    join(*map(Path, sys.argv[1:]))
