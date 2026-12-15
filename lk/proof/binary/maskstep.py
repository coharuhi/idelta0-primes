"""Count only dyadic positions strictly below both b and m. Doubling b adds at most one."""
from blockcount import *


def masks(m, b, w):
    return CT.scan0(m, lambda i: mask(b, i), m, w)


def items(m, g, u):
    return CT.scan0(width(m), lambda j: mark(m, g, j), width(m), u)


def frame(m):
    return [*CT.guards, LE(m, CT.high), LE(width(m), CT.high), LT(W.Z, m)]


def prove():
    O, Z = W.O, W.Z
    m, b, u, v, t, w, z = vv(2975, 7)
    j = V(2934)
    db = hyp(dy(b))
    pb = proj(db, 0)
    hs = frame(m)
    pm = hyp(hs[-1])
    small = le_le(use(pa(7, m), pm), hyp(hs[-3]))
    low = lambda i: mask(b, i)
    high = lambda i: mask(twice(b), i)
    single = lambda i: EQ(i, i)
    rule = cut(small, generic(high, low, single, m, O, b))
    h = hyp(low(j))
    grow = pair(proj(h, 0), lt_trans(proj(h, 1), add_pos_left(b, pb)))
    delta = AND(high(j), -low(j))
    strong0, no = split(hyp(delta))
    dj, short = split(strong0)
    ge = prove_by_contra(LT(j, b), pair(dj, hyp(LT(j, b))), no)
    le = prove_by_contra(LT(b, j), short, spacing(b, j, db, dj, hyp(LT(b, j))))
    eb = D.anti(le, ge)
    pos = placed(O, b, single, j)
    forward = give(pos, Z, pa(6), pair(trans(eb, flip(pa(1, b))), refl(Z)))

    def single_hit(lt, data):
        t0 = D.anti(D.from_succ(t, Z, H(flip(Y.zero_l(O)), lt)), pa(5, t))
        e = combine(proj(data, 0), lift(t0, lambda u: add(b, u)), pa(1, b))
        hi = pair(db, add_pos_left(b, pb))
        out = pair(hi, prove_by_contra(low(b), proj(hyp(low(b)), 1), pa(15, b)))
        return rw(flip(e), lambda y: AND(high(y), -low(y)), out)
    relation = intro_all([(j, m)], pair(intro(h.f, grow), equiv(delta, pos, forward, get(hyp(pos), t, single_hit))))
    inside, outside = split(use(rule, relation))
    # Count the single index 0 directly.
    unit = CT.Count(O, single)

    def single_total(lw, hw):
        def atzero(lz, hz):
            rise = cut(hw, cut(hz, unit.step(Z, pa(6), w, z, lz, refl(Z))))
            rise = cut(rw(flip(Y.zero_l(O)), lambda a: unit.val(a, w), hw), rise)
            return combine(rise, lift(law(unit.zero, z, lz, hz), suc), Y.zero_l(O))
        eq0 = get(at(unit.exists, Z), z, atzero)
        return eq0
    idx = [(u, CT.bound(m)), (v, CT.bound(m))]
    lu, lv = [hyp(LT(x, n)) for x, n in idx]
    a, h0 = hyp(masks(m, twice(b), u)), hyp(masks(m, b, v))

    def advance(lt):
        def choose(lw, hw):
            total = law(inside, D.discard(b, m, lt), u, lu, v, lv, w, lw, a, h0, hw)
            return cut(lw, trans(total, lift(single_total(lw, hw), lambda x: add(v, x))))
        return cut(small, get(at(unit.exists, O), w, choose))
    exact = advance(hyp(LT(b, m)))

    def beyond(ge):
        e = law(outside, ge, u, lu, v, lv, a, h0)
        return left(flip(e), weak_lt(max0(v)))
    le = by_cases(LT(b, m), lambda _: same_le(exact), beyond)
    step = gen(b, intro(db.f, intro_all(idx, intros([a.f, h0.f], pair(le, intro(LT(b, m), exact))))))
    col = CT.Count(m, lambda t: mask(O, t))
    i = V(471)
    seen = hyp(mask(O, i))
    miss = prove_by_contra(seen.f, proj(seen, 1), use(pa(7, i), proj(proj(seen, 0), 0)))
    empty = CT.zero(m, col, intro_all([(i, m)], miss))
    avail = gen(b, at(CT.Count(m, low).exists, m))
    return gens([*CT.frm, m], intros(hs, pack(avail, empty, step)))


if __name__ == '__main__':
    run(prove)
