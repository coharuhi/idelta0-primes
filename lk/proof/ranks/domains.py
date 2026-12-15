"""An arithmetic guard on interval addresses and prefixes. No coding of a list of powers."""
from uniform import *
import smooth


def rank(B, m, j, x):
    l, k = vv(280, 2)
    return AND(smooth.dy(x), Bex(l, suc(x), AND(EQ(add(x, l), add(W.O, mul(B, l))), Bex(k, suc(x), EQ(l, add(mul(m, k), j))))))


def width(B, J, H, j, w):
    m, x = vv(1002, 2)
    return Bex(m, B, conj(LT(J, m), EQ(B, suc(m)), smooth.dy(B),
            Bex(x, suc(H), AND(EQ(mul(w, x), H), rank(B, m, j, x)))))


def endrank(B, J, H):
    m = V(1002)
    return Bex(m, B, conj(LT(J, m), EQ(B, suc(m)), smooth.dy(B), rank(B, m, J, H)))


def domain0(ctx, j, w, s):
    q, Q, J, I, L, K = ctx[6:12]
    return AND(width(q, J, I, j, w), width(K, J, L, j, s))


def valid0(ctx, j, i, p):
    m, n = vv(982, 2)
    I, L = ctx[9:11]
    return Bex(m, suc(I), Bex(n, suc(L), conj(domain0(ctx, j, m, n), LT(i, m), LT(p, n))))


def prove():
    B, J, H0, j, w, i, a, m, x, y = vv(1008, 10)
    Z, O = W.Z, W.O
    base = hyp(endrank(B, J, H0))

    def init(lm, data):
        before, eq, dy, r = split(data, 4)
        one = use(pa(7, H0), proj(proj(r, 0), 0))
        v = V(1003)
        inner = Bex(v, suc(H0), AND(EQ(mul(O, v), H0), rank(B, m, J, v)))
        witness = give(inner, H0, at(D.gt, H0), pair(smooth.one_l(H0), r))
        return pack(D.bounded_succ(one), pa(6), give(width(B, J, H0, J, O), m, lm, pack(before, eq, dy, witness)))
    top = intro(base.f, get(base, m, init))
    pred = reuse.copy('rank_step')
    next0, li, la, wid = map(hyp, [LT(j, J), LT(i, w), LT(a, B), width(B, J, H0, suc(j), w)])
    addr = add(mul(B, i), a)
    nw = mul(B, w)

    def step(lm, data):
        before, eq, dy, info = split(data, 4)
        lt = le_lt(D.discard(j, J, next0), before)
        rule = apply(at(pred, J, B, m), before, eq, dy)

        def start(lx, body):
            val, r = split(body)
            prev = apply(at(rule, j, x), lt, r)

            def take(ly, result):
                rel, small = split(result)
                p = proj(proj(small, 0), 0)
                hit = combine(P.identity_eq(mul(nw, y), mul(w, mul(B, y))), lift(rel, lambda a: mul(w, a)), val)
                bound0 = right(hit, right(pa(12, y, nw), D.factor(p, nw)))
                v = V(1003)
                nested = Bex(v, suc(H0), AND(EQ(mul(nw, v), H0), rank(B, m, j, v)))
                witness = give(nested, y, lt_trans(ly, lx), pair(hit, small))
                mark = give(width(B, J, H0, j, nw), m, lm, pack(before, eq, dy, witness))
                high = D.under(B, addr, proj(dy, 0), i, a, la, refl(addr))[1]
                upper = lt_le(high, D.times_l(proj(dy, 0), D.discard(i, w, li)))
                return pack(D.bounded_succ(bound0), upper, lt_le(upper, bound0), mark)
            return get(prev, y, take)
        return get(info, x, start)
    down = gens([j, w, i, a], intros([next0.f, li.f, la.f, wid.f], get(wid, m, step)))
    return gens([B, J, H0], pair(top, down))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
