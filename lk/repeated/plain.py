"""Lossless renderer of the streamed LK representation."""
from struct import Struct
import sys
tags = '0 1 v + * < = R | E id eq pa ind refl or w c ex all and cut'.split()
counts = [0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 4, 4, 2, 1, 3, 2, 2, 4, 4, 4, 3]
skip = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 2, 2]


def plain(src):
    ints = [Struct('='+'i'*j) for j in range(5)]

    def read(n):
        s = ints[n] if n < 5 else Struct('='+str(n) + 'i')
        return s.unpack(src.read(s.size))

    def ref(i):
        return terms[i] if i > 0 else -terms[-i]

    terms = [0]
    counter = 0
    while True:
        t, = read(1)
        if t == 26:
            print('end', *read(1))
            if src.read(1):
                raise ValueError('extra data')
            return
        if t == 25:
            n, m = read(2)
            print('keep', *read(n))
            terms = [0] + [terms[i] for i in read(m)]
            continue
        xs = read(counts[t])
        k = skip[t]
        print(tags[t], *xs[:k], *map(ref, xs[k:]))
        if t < 10:
            counter += 1
            terms.append(counter)

if __name__ == '__main__':
    plain(sys.stdin.buffer)
