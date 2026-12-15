"""Supply the signed-pair hypotheses simultaneously for the full list of original differences."""
from pair_columns import *
import pair_columns as PC, differences as DD, neighbors as NB, suffix_tree as NT, reset as RS


def boot_original(path):
    init_cols(path)
    global n, u, q, comp, cap, e, root, y, I, J, p, s, a, b, mask
    n = u0 = PC.n
    u, comp, cap = PC.u, PC.comp, PC.cap
    I, J, p, s, a, b = vv(892, 6)
    y = PC.y
    e, root = vv(925, 2)
    q = PC.q = n
    DD.u = NB.u = NT.u = RS.u = u
    mask = PC.mask


def prove():
    host = at(reuse.copy('differences'), n, u, cap, e, root)
    hs, host = elims(host, 8)
    _, exist, one, odd, stable, _ = split(host, 6)
    ly, li = hyp(LT(y, u)), hyp(LT(I, n))

    def body(lp, ls, g):
        t = Bex(p, cap, Bex(s, cap, DD.components(I, y, p, s)))
        return intro_exists(t, [(p, lp), (s, ls)], g)
    all0 = intro_all([(I, n), (y, u)], wrap_ex(many(exist, (I, li), (y, ly)), [p, s], body))
    bs = [(I, n), (y, u), *bounds([p, s, a, b], cap)]
    single = intro_all(bs, many(one, *[(x, hyp(LT(x, u))) for x, u in bs]))
    i, j = V(838), V(3822)
    la, lb, ne = hyp(LT(i, n)), hyp(LT(j, n)), hyp(-EQ(j, i))
    goal = sign(i, j, DD.components)
    want = Bex(mask, u, goal)

    def pick(idx, lidx, earlier, left):
        def choose(lm, g):
            z, t, r, d = vv(825, 4)
            bs = [(z, u), (t, u), (r, cap), (d, cap)]
            lz, lt, lr, ld = [hyp(LT(x, u)) for x, u in bs]
            hit = hyp(change(u, mask, z, t))
            near = give(NB.neighbor(idx, z, t), mask, lm, pair(proj(g, 1), hit))

            def move(k, lk, flip):
                params = [(k, lk), (z, lz), (r, lr), (d, ld)]
                if flip:
                    ready = many(odd, *params, (t, lt))
                else:
                    ready = use(many(stable, *params, (idx, lidx), (t, lt)), earlier)
                return intro_all(bs, intro(hit.f, use(ready, near)))
            flips = pair(move(i, la, left), move(j, lb, not left))
            law = or1(flips, W.expr[goal][2]) if left else or2(W.expr[goal][1], flips)
            return give(want, mask, lm, law)
        return get(inst(hyp(hs[1]), idx, lidx), mask, choose)
    joined = tri(i, j, lambda lt: pick(i, la, lt, True), lambda eq: absurd(flip(eq), ne, want), lambda lt: pick(j, lb, lt, False))
    rule = intro_all([(i, n), (j, n)], intro(ne.f, joined))
    assert [g.f for g in [all0, single, rule]] == [*standard(DD.components), needed(DD.components)]
    return gens([n, u, comp, e, root], intros(hs, pack(all0, single, rule)))


if __name__ == '__main__':
    boot_original(sys.argv[1])
    W.finish(prove())
