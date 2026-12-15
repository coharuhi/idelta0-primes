"""Sharp divisor counts through the cutoff and a strict bound at the lifted rank."""
from degreebudget import *
from pairednodes import locate
from height import floor_size, base_laws
from lift_budget import lift_size
from precision import power
from word_average import num
from raised import grow_dy


class PriceDomain(CountDomain):
    def __init__(self):
        super().__init__()
        self.price = self.prior('gaincount')
        self.scale = self.prior('degreebudget')


def prepare(mod, m):
    args = [*CT.frm, m, *map(hyp, frame(m))]
    begin, advance = split(law(mod.scale, *args))
    seen, empty, step = split(law(previous('maskstep'), *args), 3)
    return begin, advance, seen, empty, step


def unit_value(m, price, a, g, hg, u, lu, hit, seen, empty):
    O = W.O
    z = V(3031)

    def take(lz, h):
        e = law(empty, z, lz, h)
        proof = bound_at(m, price, a, a, O, g, u, z, hg, Y.dy_one(), pa(10, a), lu, lz, hit, h)
        return rw(e, lambda w: W.sub(proof.f, z, w), proof)
    return get(at(seen, O), z, take)


def prove():
    mod = PriceDomain()
    m, a, g, t, u, v, q, s, J, Q = vv(3032, 10)
    Z, O = W.Z, W.O

    def exact():
        begin, advance, seen, empty, _ = prepare(mod, m)

        def priced(a):
            return Bex(t, suc(a), charge(m, a, t))
        base = give(priced(O), Z, at(D.zgt, O), begin)

        def step(k, dk, old):
            def next0(lt, h):
                price = lt_le(add_lt(lt, O), D.add_r(D.discard(k, twice(k), add_pos_left(k, proj(dk, 0))), O))
                return give(priced(twice(k)), suc(t), price, law(advance, k, t, dk, h))
            return get(old, t, next0)
        all_ = dyadic(a, priced, base, step)
        short = hyp(LE(a, m))
        hg = hyp(lead(g, a))
        idx = [(u, CT.bound(width(m))), (v, CT.bound(m))]
        lu, lv = [hyp(LT(x, n)) for x, n in idx]
        fu, fv = hyp(items(m, g, u)), hyp(masks(m, a, v))

        def evaluate(_, p):
            left = unit_value(m, p, a, g, hg, u, lu, fu, seen, empty)

            def second(lz, h):
                # F(1)=0. Reading the same price at g=1 gives the exact mask count.
                z = V(3031)
                other = bound_at(m, p, a, O, a, O, z, v, lead_self(O, Y.dy_one()), proj(hg, 0), Y.one_l(a), lz, lv, h, fv)
                zero = law(proj(proj(law(mod.price, *CT.frm, m, *map(hyp, frame(m))), 1), 0), z, lz, h)
                e = combine(flip(pa(1, u)), use(proj(left, 1), short), flip(use(proj(other, 1), short)), lift(zero, lambda s: add(s, v)), Y.zero_l(v))
                return e
            supply = proj(law(mod.price, *CT.frm, m, *map(hyp, frame(m))), 0)
            return get(at(supply, O), V(3031), second)
        result = get(law(all_, a, proj(hg, 0)), t, evaluate)
        return gens([*CT.frm, m, a, g], intros([*frame(m), short.f, hg.f], intro_all(idx, intros([fu.f, fv.f], result))))

    def strict():
        M = power(q, 8)
        N = lift_size(Q, floor_size(q))
        hs = [*base_laws(q, s, J, Q), LE(num(16), q)]
        begin, advance, seen, empty, _ = prepare(mod, M)

        def replace(i, r):
            tag, args = locate(i)
            if tag == 178 and len(args) == 1:
                return charge(M, args[0], r)
            return R(i, r)
        result = law(expand.copy('lift_height', replace), q, s, J, Q, *map(hyp, hs))
        i, j = V(1146), V(1147)
        rule = gens([i, j], at(advance, i, j))
        budget = apply(result, begin, rule)
        pg, lg = hyp(LT(Z, g)), hyp(LT(g, N))
        lu = hyp(LT(u, CT.bound(width(M))))
        fu = hyp(items(M, g, u))

        def degree(_, hg):
            da, low, _ = split(hg, 3)

            def price(lt, p):
                value = unit_value(M, p, a, g, hg, u, lu, fu, seen, empty)
                return le_lt(D.left(pa(1, u), proj(value, 0)), lt)
            return get(law(budget, a, lt_trans(le_lt(low, lg), max0(N)), da), t, price)
        end = get(law(mod.find, g, pg), a, degree)
        return gens([*CT.frm, q, s, J, Q], intros([*frame(M), *hs], intro_all([(g, N), (u, CT.bound(width(M)))], intros([pg.f, fu.f], end))))
    return mod.finish(pair(exact(), strict()))


if __name__ == '__main__':
    run(prove)
