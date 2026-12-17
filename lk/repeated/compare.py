"""Compare the seeking algorithm with a sequential expansion, line by line."""
from pathlib import Path
from .plain import counts, tags, skip
from .seek import Derivation
from struct import Struct
import sys
nrefs = dict.fromkeys(('or', 'c', 'w', 'ex', 'all'), 1) | {'and': 2, 'cut': 2}


def test(program, depth, src):
    p = Derivation(program, depth)
    structs = [Struct('='+'i'*j) for j in range(5)]

    def read(n):
        s = structs[n] if n < 5 else Struct('='+str(n) + 'i')
        return s.unpack(src.read(s.size))

    ids = [[0], [0]]
    sizes = [0, 0]

    def at(k, i):
        return ids[k][i] if i > 0 else -ids[k][-i]

    while True:
        t, = read(1)
        if t == 26:
            if at(1, read(1)[0]) != p.root or tuple(sizes) != p.total or src.read(1):
                raise ValueError('wrong end')
            print('Matched all', sizes[1], 'proof lines and', sizes[0], 'syntax declarations')
            return
        if t == 25:
            n, m = read(2)
            ids[1] = [0] + [ids[1][i] for i in read(n)]
            ids[0] = [0] + [ids[0][i] for i in read(m)]
            continue
        xs = read(counts[t])
        k = skip[t]
        tag = tags[t]
        kind = int(t >= 10)
        num = nrefs.get(tag, 0)
        cmd = (tag, *(at(1, i) for i in xs[:num]), *xs[num:k], *(at(0, i) for i in xs[k:]))
        sizes[kind] += 1
        ids[kind].append(sizes[kind])
        target = p.line(kind, sizes[kind])
        if cmd != target:
            raise ValueError((sizes, cmd, target))

if __name__ == '__main__':
    test(Path(sys.argv[1]), int(sys.argv[2]), sys.stdin.buffer)
