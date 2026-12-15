"""Insert the least eligible word into the field-size reconstruction proof."""
from tight import *
from common_anchor import parts, expand
from anchor import tagged
from functools import cache


def incident(y, r, z, c):
    a, b = vs(3720, 2)
    return Bex(a, C.rad, Bex(b, C.rad, conj(EQ(z, add(mul(C.rad, b), a)), C.a.hit(y, r, c, a), C.a.hit(y, r, C.n, b))))


def accept(y, r, z, c, p):
    return AND(tagged(27, y, r, p), AND(tagged(28, z, c, p), tagged(29, p)))


def out(y, r, j):
    z, p = map(V, [3702, 3703])
    return AND(-tagged(24, y), Bex(z, C.m, AND(incident(y, r, z, j), Bex(p, C.bank, accept(y, r, z, j, p)))))


def eligible(y, r, j, p):
    z = V(3702)
    return AND(-tagged(24, y), Bex(z, C.m, AND(incident(y, r, z, j), accept(y, r, z, j, p))))


def signal(y, r, i, p):
    return tagged(32, y, r, i, p)


def choose_test(y, r, j, test):
    p, z = vs(1911, 2)
    yes = eligible(y, r, j, p)
    least = AND(yes, Ball(z, p, -eligible(y, r, j, z)))
    return Bex(p, C.bank, AND(least, test(p)))


def use_choice(a, b):
    if b != W.Z:
        return R(a, b)
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if tag not in [21, 22, 23]:
        return R(a, b)
    y, r, i, j = xs
    if tag == 23:
        return choose_test(y, r, i, lambda p: eligible(y, r, j, p))
    return choose_test(y, r, j, lambda p: signal(y, r, i, p) * (1 if tag == 21 else -1))


def equivalence(y, r, n):
    j, p, z, t, u = map(V, [507, 1911, 3702, 3703, 1917])
    rel = out(y, r, j)
    some = Bex(p, C.bank, eligible(y, r, j, p))
    low, hit = split(hyp(rel))

    def point(v):
        return incident(y, r, v, j)

    def works(v):
        return Bex(t, C.bank, accept(y, r, v, j, t))

    def got(lz, approved):
        draw, success = split(approved)

        def inside(lp, candidate):
            meet = Bex(z, C.m, AND(point(z), accept(y, r, z, j, u)))
            return give(some, u, lp, pair(low, give(meet, z, lz, pair(draw, candidate))))
        return get(success, u, inside)
    first = intro(rel, get(hit, z, got))

    def back(lp, candidate):
        low, options = split(candidate)

        def restore(lz, meeting):
            draw, meta = split(meeting)
            match = give(works(z), u, lp, meta)
            target = Bex(z, C.m, AND(point(z), works(z)))
            return pair(low, give(target, z, lz, pair(draw, match)))
        return get(options, z, restore)
    second = intro(some, get(hyp(some), u, back))
    return intro_all([(j, n)], pair(first, second))


def build():
    h, b, u, m = vs(460, 4)
    n, s, q, d, D0, bank = C.n, C.s, C.q, C.h, C.d, C.bank
    params = [h, b, u, m, n, s, d, D0, bank]
    y, r = map(V, [555, 558])

    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if key == 0:
            return out(y, r, *args)
        if key == 11:
            return eligible(y, r, *args)
        if key == 12:
            return signal(y, r, *args)
        return R(a, b)
    smooth.Z, smooth.O = W.Z, W.O
    smooth.a, smooth.c, smooth.k = vs(240, 3)
    ranks.Z, ranks.O = W.Z, W.O
    frame, facts, req = space(h, q, [b, u, m])
    B = frame[3]
    tests = mul(q, n)
    vars0 = frame + [n, tests, q, d, D0, bank]
    target = expand.copy('selection', insert)
    hyps, lemma = guards_of(at(target, *vars0))
    assert len(hyps) == 14
    p = proj(C.P0.field0, 0)
    cmp = bounds(q, n, p)

    def size(z):
        return le_lt(cmp(z, span.up(q, 8)), at(D.gt, span.up(q, 8)))
    proofs = [*facts, size(W.O), cmp(tests, C.m), size(mul(tests, W.O)), cmp(n, C.m), size(mul(n, W.O)),
            size(mul(tests, twice(mul(W.O, W.O)))), equivalence(y, r, n)]
    for j, f in enumerate(proofs):
        assert f.f == hyps[j], (j, show(f.f, 7), show(hyps[j], 7))
        lemma = cut(f, lemma)
    axis = [(y, C.a.Y), (r, C.m)]
    assumptions = []
    for f in hyps[11:]:
        g = bounded_all(axis, f)
        assumptions.append(g)
        lemma = cut(many(hyp(g), *((x, hyp(LT(x, b))) for x, b in axis)), lemma)
    estimates = [intro_all(axis, f) for f in split(lemma, 4)]
    rename = {840: 3950, 841: 3951, 3700: 3952}
    src = expand.copy('tight', use_choice, lambda j: rename.get(j, j))
    hs, pr = guards_of(at(src, *params))
    assert len(hs) == 21
    for j, f in enumerate(estimates):
        assert hs[10 + j] == f.f, (j, show(hs[10 + j], 10), show(f.f, 10))
        pr = cut(f, pr)
    return gens(params, intros([*hs[:10], *assumptions, *hs[14:]], pr))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
