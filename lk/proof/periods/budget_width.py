"""Use the old dyadic rank of h to meet the S175 size test at g=2^16(h+2)."""
from budget_radix import *
from stopping import radix, oldradix, limit
from actual_indices import predecessor
from domains import rank


def candidate(h):
    return doubled(radix(h), 16)


def request_size(h, b):
    return rep(add(alphabet(candidate(h)), limit(b)), 24)


def ceiling(a):
    t = mul(twice(W.O), add(a, extra()))
    return add(twice(twice(W.O)), add(mul(t, t), rep(doubled(W.O, 19), 19)))


def qualifies(t, cap):
    j = V(3)
    B = alphabet(t)
    return AND(dy(t), Bex(j, B, conj(*rank_frame(t, B, cap, j))))


def maximum(t, cap):
    g = V(332)
    return W.A(g, IF(qualifies(g, cap), LE(g, t)))


def budget_le(a, p):
    O = W.O
    tw = twice(O)
    plus = add(a, extra())
    t = mul(tw, plus)
    lt = le_le(D.in_sum(a, extra()), D.factor(twice_pos(pa(6)), plus))
    price = le_le(lt, D.factor(lt_le(p, lt), t))
    K = rep(doubled(O, 19), 19)
    step = add(mul(t, t), K)
    f = twice(tw)
    return le_le(le_le(price, D.in_sum(mul(t, t), K)), right(pa(3, step, f), D.in_sum(step, f)))


def prove():
    h, b, t = vv(880, 3)
    j, x, v, w = vv(883, 4)
    a = radix(h)
    g = candidate(h)
    B = alphabet(g)
    L = limit(b)
    U = add(B, L)
    request = request_size(h, b)
    cap = ceiling(request)
    hs = [oldradix(b, h), maximum(t, cap)]
    old, maximum0 = map(hyp, hs)
    low, da, _, rank0 = split(old, 4)
    minimum = setup_normal()[2](num(16), a, low)
    dg, db, high, bound = split(law(previous('budget_radix'), a, minimum, da), 4)
    pb = proj(db, 0)
    pu = lt_le(pb, D.in_sum(B, L))
    room = budget_le(request, lt_le(pu, grow_le(pu, 24)))
    up = previous('rank_change')
    dbl0 = previous('rank_double')
    grow = previous('advance_rank')

    def start(j, base, lj):
        deep = use(at(D.pred, g, j), H(base, high))
        pj = lt_trans(proj(dg, 0), deep)
        step = proj(law(grow, B, j, pj, base, db), 1)
        carry = law(up, h, L, j, B, da, base, pj, db, bound)
        target = rank_frame(g, B, cap, j)[3]

        def height(lx, rx):
            def base0(lv, rv):
                # Raise the height from h to h+2, then double it sixteen times.
                value, k0 = v, a
                size = le_le(last_le(lv), growth_le(le_le(last_le(lx), right(pa(3, L, B), D.in_sum(L, B))), 6))
                for i, k in enumerate([h, suc(h)]):
                    rv = law(step, k, value, rv)
                    value = mul(B, value)
                    lift0 = le_le(D.in_sum(B, L), grow_le(pu, 6 + i))
                    size = prod_bound(lift0, size)
                for _ in range(16):
                    rv = law(dbl0, B, j, k0, value, pj, base, rv)
                    k0 = twice(k0)
                    value = mul(value, value)
                    size = prod_bound(size, size)
                return give(target, value, under(le_le(size, room)), rv)
            return get(law(carry, x, lx, rx), v, base0)
        final = get(rank0, x, height)
        ok = pack(deep, base, db, final)
        return give(parts(qualifies(g, cap), 2)[1], j, lj, ok)
    ok = pair(dg, predecessor(B, pb, j, start))
    out = law(maximum0, g, ok)
    return gens([h, b, t], intros(hs, out))


if __name__ == '__main__':
    run(prove)
