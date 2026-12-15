"""Pack the 24 arithmetic witnesses into one number by a balanced pairing tree."""
from pair_numbers import *
import sys
sys.setrecursionlimit(50000)


def halves(xs):
    n = len(xs) // 2
    return xs[:n], xs[n:]


def encode_tuple(xs):
    if len(xs) == 1:
        return xs[0]
    return pack2(*(encode_tuple(ys) for ys in halves(xs)))


def package_bounds(xs, lemma):
    if len(xs) == 1:
        return [pa(15, xs[0])]
    children = halves(xs)
    fst, snd, _ = split(at(lemma, *(encode_tuple(a) for a in children)), 3)
    return [le_le(p, bound) for child, bound in zip(children, [fst, snd]) for p in package_bounds(child, lemma)]


def extract_numbers(xs, ys, e, lemma):
    if len(xs) == 1:
        return [e]
    left, right = halves(xs), halves(ys)
    same = split(use(at(split(at(lemma, *(encode_tuple(a) for a in left)), 3)[2],
                         *(encode_tuple(a) for a in right)), e))
    return [eq0 for l, r, info in zip(left, right, same) for eq0 in extract_numbers(l, r, info, lemma)]


def encoding_arity():
    return 24


def prove():
    n = encoding_arity()
    xs, ys = vv(3670, n), vv(3700, n)
    lemma = previous('pair_numbers')
    bounds = package_bounds(xs, lemma)
    eq = hyp(EQ(encode_tuple(xs), encode_tuple(ys)))
    laws = extract_numbers(xs, ys, eq, lemma)
    assert [p.f for p in laws] == [EQ(x, y) for x, y in zip(xs, ys)]
    return gens(xs, pair(pack(*bounds), gens(ys, intro(eq.f, pack(*laws)))))


if __name__ == '__main__':
    run(prove)
