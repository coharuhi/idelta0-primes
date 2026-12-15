"""Use the actual sign-count threshold for passing words."""
from selected import *


def init_pass():
    global h, b, u, m, params, B, E, tests, storage
    h, b, u, m = vs(460, 4)
    params = [h, b, u, m, C.n, C.s, C.h, C.d, C.bank]
    base, tape, pred = b, u, m
    for _ in range(20):
        pred = add(mul(base, pred), pred)
        base, tape = mul(base, base), mul(tape, tape)
    storage = [h, base, tape, pred]
    B = suc(span.up(C.q, 8))
    tests = mul(C.q, C.n)
    E = C.d


def score(y, r, p, good, v):
    off = 2950 + 24 * (25 if good else 26)
    i, t, x = map(V, [off + 1, off + 4, off + 5])
    flag = signal(y, r, i, p) * (1 if good else -1)
    bit = AND(IF(flag, EQ(x, W.O)), IF(-flag, EQ(x, W.Z)))
    weight = clamp(LT(i, tests), t, Ball(x, B, IF(bit, EQ(t, x))))
    return W.syntax('S', *storage, tests, tests, v, i, t, weight)


def high(l, w):
    return LE(add(mul(E, l), tests), mul(E, w))


def criterion(y, r, p):
    l, w = vs(3970, 2)
    return Ball(l, B, IF(score(y, r, p, False, l), Ball(w, B, IF(score(y, r, p, True, w), high(l, w)))))


def substitute(a, b):
    if b != W.Z:
        return R(a, b)
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    return criterion(*xs) if tag == 27 else R(a, b)


def free_choice():
    rename = dict(zip([460, 461, 462, 463, 840, 554], range(3980, 3986)))
    return expand.copy('selected', substitute, lambda j: rename.get(j, j))


def prove_quality(hypothesis):
    y, r, j, p, l, w, z = map(V, [555, 558, 507, 509, 2600, 2601, 3702])
    axis = [(y, C.a.Y), (r, C.m), (j, C.n), (p, C.bank)]
    raw = many(hyp(hypothesis), *((t, hyp(LT(t, n))) for t, n in axis))
    lo, hi = score(y, r, p, False, l), score(y, r, p, True, w)
    ll, lw = map(hyp, [LT(l, B), LT(w, B)])
    related = use(inst(use(inst(raw, l, ll), hyp(lo)), w, lw), hyp(hi))
    candidate = -W.expr[related.f][1]

    def at_anchor(_, data):
        passed = proj(proj(data, 1), 0)
        return use(inst(use(inst(passed, l, ll), hyp(lo)), w, lw), hyp(hi))
    answer = get(proj(hyp(candidate), 1), z, at_anchor)
    return intro_all(axis, gen(l, intros([ll.f, lo], gen(w, intros([lw.f, hi, candidate], answer)))))


def finish():
    init_pass()
    hs, pr = guards_of(at(free_choice(), *params))
    assert len(hs) == 20
    qual = prove_quality(hs[10])
    assert qual.f == hs[10]
    return gens(params, intros([*hs[:10], *hs[11:]], cut(qual, pr)))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(finish())
