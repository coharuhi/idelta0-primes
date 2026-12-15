"""Unique prime supporting a primary divisor, and cancellation of a factor coprime to it."""
from divtools import *


def prove():
    mod = PrimeDomain()
    f, p, r, t, y, d, w, v, k = vv(2900, 9)
    hf = hyp(primary(f, p))
    hr = hyp(primary(f, r))
    hp, hi, _ = split(hf, 3)
    pf, pp = nonzero(hi), nonzero(proj(hp, 0))
    pfactor = mod.own(f, p, hf)
    proper = mod.dominant(f, r, hr, p, proj(hp, 0), pfactor)
    un = mod.prime_factor(p, r, hp, proj(proj(hr, 0), 0), proper)
    unique = gens([f, p, r], intros([hf.f, hr.f], flip(un)))
    cond = hyp(multiple(f, t, y))
    miss = hyp(-divides(p, y))

    def found(_, g):
        okay, df, dt = split(g, 3)
        pd, good = split(okay)

        def quotient(_, gw):
            _, pw, *_ = mod.product_facts(d, w, f, gw, pf)
            c = mod.calc()
            e = c.match(M(d, w), f, gw)

            def unit(eq0):
                same = combine(flip(c.law('*1', d)), c.mul(refl(d), eq0), e)
                return rw(same, lambda a: divides(a, t), dt)

            def large(big):
                wf = divide_on(mod, c, w, d, f, trans(c.law('*c', w, d), e), pw)
                pwit = mod.dominant(f, p, hf, w, big, wf)
                fy = read_multiple(c, f, d, y, good)

                def choose_v(_, gv):
                    def choose_k(_, gk):
                        calc = mod.calc(3200)
                        calc.register(M(d, y), c.val(M(d, y)), c.graph(M(d, y)))
                        calc.register(M(d, w), c.val(M(d, w)), c.graph(M(d, w)))
                        ev = calc.match(M(f, v), calc.val(M(d, y)), gv)
                        ek = calc.match(M(p, k), w, gk)
                        same = combine(flip(calc.law('*a', d, w, v)), calc.mul(e, refl(v)), ev)
                        hit = mod.cancel_eq(calc, d, M(w, v), y, same, pd)
                        proof = combine(flip(calc.law('*a', p, k, v)), calc.mul(ek, refl(v)), hit)
                        bad = divide_on(mod, calc, p, M(k, v), y, proof, pp)
                        return calc.finish(absurd(bad, miss, divides(f, t)))
                    return get(pwit, k, choose_k)
                return get(fy, v, choose_v)
            return c.finish(with_le(use(pa(7, w), pw), large, unit))
        return get(df, w, quotient)
    result = get(law(mod.least, f, y, t, pf, cond), d, found)
    coprime = gens([f, p, t, y], intros([hf.f, cond.f, miss.f], result))
    return mod.finish(pack(gens([f, p], intro(hf.f, pfactor)), unique, coprime))


if __name__ == '__main__':
    main(prove)
