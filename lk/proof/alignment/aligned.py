"""Average of a test on the aligned block of width d at seed x."""
from halves import *
import span
from wide_depth import WIDE_DEPTH


def end(f):
    return W.expr[f][2]


def body(f):
    return -end(-end(f))


def prepare(source, n, c):
    total, uniq, leaves, join = split(source, 4)
    start, wide, m = vv(2390, 3)
    raw = end(end(at(total, start, wide).f))
    v0 = W.expr[raw][1]
    core = body(raw)

    def rate(l, d, v):
        return W.sub(W.sub(W.sub(core, start, l), wide, d), v0, v)

    def avg(d, x, v):
        h = V(2357)
        return Bex(h, n, AND(item(n, d, x, h), rate(h, d, v)))
    return (total, uniq, leaves, join), rate, avg


def prove():
    h, b, u, r, n, c = vv(2290, 6)
    d, x, y, v, w, s, l, k = vv(2380, 8)
    Z, O = W.Z, W.O
    fr = span.frame(h, b, u, r)
    base = [*fr, LT(Z, h), LE(n, span.up(h, WIDE_DEPTH))]
    source = apply(at(reuse.copy('rootavg'), h, b, u, r, n, c), *map(hyp, base))
    (total, uniq, leaves, join), rate, avg = prepare(source, n, c)
    dn, dd = hyp(Y.dy(n)), hyp(Y.dy(d))
    pd = proj(dd, 0)
    lx, ly = hyp(LT(x, n)), hyp(LT(y, n))
    ld = hyp(LE(d, n))
    blocks, one, special = split(use(at(reuse.copy('blocks_at'), n), dn), 3)

    def provide(ll, loc):
        lim, cell = split(loc)

        def give0(lv, g):
            return give(Bex(v, suc(c), avg(d, x, v)), v, lv, give(avg(d, x, v), l, ll, pair(cell, g)))
        return get(apply(at(total, l, d), pd, lim), v, give0)
    available = gens([d, x], intros([dd.f, ld.f, lx.f], get(apply(at(blocks, d, x), dd, ld, lx), l, provide)))

    def show_rate(d, x, k, v, pd, found, g):
        def read(ll, data):
            loc, f = split(data)
            same = apply(at(one, d, x, l, k), pd, loc, found)
            return rw(same, lambda a: rate(a, d, v), f)
        return get(g, l, read)

    def unique(ll, data):
        loc, f = split(data)
        g = show_rate(d, x, k, w, hyp(pd.f), loc, hyp(avg(d, x, w)))
        return apply(at(uniq, k, d, v, w), hyp(pd.f), f, g)
    single = gens([d, x, v, w], intros([pd.f, avg(d, x, v), avg(d, x, w)], get(hyp(avg(d, x, v)), k, unique)))
    unit, large = split(inst(special, x, lx))
    leaf = inst(leaves, x, lx)
    g = show_rate(O, x, x, v, pa(6), unit, hyp(avg(O, x, v)))

    def evaluate(i, t):
        a, b = split(leaf)
        flag = R(x, Z) if i else -R(x, Z)
        truth = use(a if i else b, hyp(flag))
        return intro(flag, apply(at(uniq, x, O, v, t), pa(6), g, truth))
    basecase = intro_all([(x, n)], gen(v, intro(avg(O, x, v), pair(evaluate(True, c), evaluate(False, Z)))))
    pn = proj(dn, 0)
    g = show_rate(n, x, Z, v, pn, large, hyp(avg(n, x, v)))

    def root(lw, f):
        same = apply(at(uniq, Z, n, v, w), pn, g, f)
        clause = intro_all([(x, n)], gen(v, intro(avg(n, x, v), same)))
        target = Bex(w, suc(c), clause.f)
        return give(target, w, lw, clause)
    rootcase = get(apply(at(total, Z, n), pn, same_le(Y.zero_l(n))), w, root)
    flipbit = hyp(change(n, d, x, y))
    small = hyp(LT(d, n))
    side = apply(at(reuse.copy('halves'), n, d, x, y), dn, dd, small, lx, ly, flipbit)

    def adjacent(lk, data):
        upper, both = split(data)
        high = show_rate(twice(d), x, k, s, twice_pos(pd), proj(upper, 1), hyp(avg(twice(d), x, s)))

        def left_first(rev):
            a, b, t, u = (y, x, w, v) if rev else (x, y, v, w)
            loc = hyp(AND(item(n, d, a, k), item(n, d, b, add(k, d))))
            lo = show_rate(d, a, k, t, pd, proj(loc, 0), hyp(avg(d, a, t)))
            hi = show_rate(d, b, add(k, d), u, pd, proj(loc, 1), hyp(avg(d, b, u)))
            out = apply(at(join, k, d, t, u, s), pd, lo, hi, high)
            if not rev:
                return out
            l0, h0 = split(out)
            return pair(P.adjust(l0, twice(s), add(add(v, w), twice(O))), P.adjust(h0, add(v, w), add(twice(s), twice(O))))
        return cases(both, left_first(False), left_first(True))
    step = gens([d, x, y, v, w, s], intros([dd.f, small.f, lx.f, ly.f, flipbit.f, avg(d, x, v), avg(d, y, w), avg(twice(d), x, s)], get(side, k, adjacent)))
    return gens([h, b, u, r, n, c], intros([*base, dn.f], pack(available, single, basecase, rootcase, step)))


if __name__ == '__main__':
    span.start(sys.argv[1])
    W.finish(prove())
