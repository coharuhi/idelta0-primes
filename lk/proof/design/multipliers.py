"""Supply capped weights for the greedy multiplier proof."""
from singleweight import *
from locate import guards_of, expand, parts


def run():
    n, B, T0, J, cap = A.n, A.B, A.L, A.J, A.cap
    z, j, s, i, new = vv(1980, 5)
    v, u, w = vv(2600, 3)
    K, F, Ht = A.K, A.F, A.H0
    O, Z = W.O, W.Z
    params = list(map(V, [451, 452, 480, 481, 482, 2010]))

    def plug(a, b):
        tag, args = parts(a)
        assert tag == 0 and len(args) == 3
        return A.cost(*args, b)
    frame = [*params[:3], cap, *params[3:5]]
    src = expand.copy('doubled', plug, lambda i: i + 100 if 1960 <= i <= 1964 else i)
    hs, out = guards_of(at(src, *frame, n, B, T0, K, J, params[-1]))
    assert len(hs) == 23
    total, bound, single = laws()

    def agree(code, idx, a, la, p, b, lb, q):
        return apply(many(at(single, code, idx, i), (a, la), (b, lb)), p, q)

    def have(code, idx, lz, lj, h, lh, val, t):
        ex = Bex(V(2054), K, A.valid(code, i, V(2054), idx, val))
        pos = pair(lz, lj)
        return pair(intro(pos.f, give(ex, h, lh, t)), intro(-pos.f, absurd(pos, hyp(-pos.f), EQ(val, Z))))
    lv, lu, lw = map(hyp, [LT(v, cap), LT(u, cap), LT(w, cap)])
    source = hyp(A.cost(Z, Z, i, v))

    def initval(h, lh, t):
        start = have(Z, Z, A.T.empty, at(D.zgt, J), h, lh, O, t)
        return agree(Z, Z, v, lv, source, O, le_lt(use(pa(7, T0), A.pMax), A.spare), start)
    origin = intro_all([(i, n), (v, cap)], intro(source.f, A.start_value(Z, i, initval)))
    lz, lj, ls = map(hyp, [LT(z, K), LT(j, J), LT(s, B)])
    legal = lt_le(lj, A.head)
    small = lt_le(ls, A.wide)
    target = hs[19]
    for _ in range(3):
        target = W.expr[-W.expr[-target][2]][2]
    h, k = vv(2082, 2)
    read0 = A.cost(z, j, i, u)
    read1 = A.cost(new, suc(j), i, v)
    mark = A.hit(i, s)
    test = AND(IF(mark, EQ(w, O)), IF(-mark, EQ(w, Z)))

    def written(ln, data):
        atj, prefix = split(data)

        def adjust(lh, root, past, last, le0):
            lt0 = hyp(LT(k, j))
            a, b, c = vv(2084, 3)

            def previous(la, lb, lc, g):
                mem, left, right, change = split(g, 4)
                saved = T.keep(prefix, k, lt0, a, la, mem)
                return intro_exists(A.step(new, i, h, k), [(a, la), (b, lb), (c, lc)],
                                   pack(saved, left, right, change))
            pre = intro_all([(k, j)], wrap_ex(inst(past, k, lt0), [a, b, c], previous))

            def finish0(dest, ld, x, low, g, transition):
                fresh = have(new, suc(j), ln, add_lt(lj, O), dest, ld, x, g)
                equal = agree(new, suc(j), v, lv, hyp(read1), x, le_lt(low, A.spare), fresh)

                def good(rule):
                    def yes(hit):
                        part = use(proj(rule, 0), hit)
                        val = use(proj(hyp(test), 0), hit)

                        def narrow(f):
                            return same_le(use(proj(part, 0), f))

                        def clipped(f):
                            return left(flip(use(proj(part, 1), f)), weak_lt(f))
                        limit = by_cases(LE(twice(u), T0), narrow, clipped)
                        derive = P.link(lift(val, lambda r: add(u, mul(u, r))), P.identity_eq(add(u, mul(u, O)), twice(u)))
                        return right(flip(derive), left(flip(equal), limit))

                    def no(hit):
                        val = use(proj(hyp(test), 1), hit)
                        eq = trans(equal, use(proj(rule, 1), hit))
                        expr = P.link(lift(val, lambda r: add(u, mul(u, r))), P.identity_eq(add(u, mul(u, Z)), u))
                        return same_le(trans(eq, flip(expr)))
                    return by_cases(mark, yes, no)
                return good(transition)
            return A.extend(new, i, h, lh, j, legal, u, pack(root, pre, last, le0), s, small, atj, finish0, True)
        actual = pair(lz, lt_trans(lj, at(D.gt, J)))
        estimate = A.extract(hyp(read0), actual, h, adjust)
        for val0, body in [(w, test), (u, read0), (v, read1)]:
            estimate = intro_all([(val0, cap)], intro(body, estimate))
        return give(target, new, ln, intro_all([(i, n)], estimate))
    some = get(T.store(z, lz, j, legal, s, small), new, written)
    repeat = intro_all([(z, K), (j, J), (s, B)], some)
    supply = {5: total, 6: bound, 7: single, 18: origin, 19: repeat, 20: T.empty}
    for v0, proof in supply.items():
        assert hs[v0] == proof.f, (v0, show(hs[v0]), show(proof.f))
        out = cut(proof, out)
    remaining = [f for idx, f in enumerate(hs) if idx not in supply]
    return gens([*A.par, *params], intros([*A.frame, *remaining], out))


if __name__ == '__main__':
    A.setup0(sys.argv[1])
    W.finish(run())
