"""The least positive d with f | d*y divides every multiplier t with f | t*y."""
from divtools import *


def prove():
    mod = DivOrder()
    f, y, d, t, a, q, r, u, v = vv(2880, 9)
    Z = W.Z
    pf = hyp(LT(Z, f))

    def test(d):
        return AND(LT(Z, d), multiple(f, d, y))

    def minimal(d):
        return Least(test).at(d)
    c = mod.calc()
    hit = mod.factor_of(f, y, c.val(M(f, y)), c.graph(M(f, y)), pf)
    start = c.finish(put_multiple(c, f, f, y, hit))
    first = give(Bex(d, suc(f), test(d)), f, max0(f), pair(pf, start))
    found = Least(test).choose(suc(f), first, d)
    goal = Bex(d, suc(f), conj(test(d), divides(d, f), divides(d, t)))
    current = hyp(multiple(f, t, y))

    def got(_, data):
        best, before = split(data)
        pd, good = split(best)

        def top(_, hd):
            def divided(lq, lr, law0):
                c = mod.calc()
                e = read_qr(c, d, t, q, r, law0)
                ft = read_multiple(c, f, t, y, current)
                fd = read_multiple(c, f, d, y, good)

                def choose_u(_, gu):
                    def choose_v(_, gv):
                        h = mod.calc(3200)
                        for s in [M(t, y), M(d, y), M(d, q), X(M(d, q), r)]:
                            h.register(s, c.val(s), c.graph(s))
                        e1 = h.match(M(f, u), h.val(M(t, y)), gu)
                        e2 = h.match(M(f, v), h.val(M(d, y)), gv)
                        w = X(u, M(q, v))
                        expand0 = h.eq(M(f, w), X(M(f, u), M(q, M(f, v))))
                        change = h.add(e1, h.mul(refl(q), e2))
                        old = h.add(h.mul(flip(e), refl(y)), h.reflex(M(q, M(d, y))))
                        reduce0 = h.eq(X(M(X(M(d, q), r), y), M(q, M(d, y))), M(r, y))
                        span = combine(expand0, change, old, reduce0)
                        rem = divide_on(mod, h, f, w, M(r, y), span, pf)
                        failed = inst(before, r, lt_le(lr, split(hd, 3)[1]))

                        def pos(pr):
                            present = pair(pr, put_multiple(h, f, r, y, rem))
                            return absurd(present, failed, EQ(Z, r))
                        zero = caseZero(r, lambda e0: e0, pos)
                        drop = combine(flip(h.law('+0', M(d, q))), h.add(h.reflex(M(d, q)), zero), e)
                        return h.finish(divide_on(mod, h, d, q, t, drop, pd))
                    return get(fd, v, choose_v)
                return c.finish(get(ft, u, choose_u))
            return wrap_ex(law(mod.ex, d, a, hd, t), [q, r], divided)
        result = get(law(mod.find, d, pd), a, top)
        return intro(best.f, intro(before.f, result))
    # Reuse the same minimality argument first at t and then at f.
    chosen = hyp(minimal(d))
    best, before = split(chosen)
    argument = gen(t, intro(current.f, apply(got(None, chosen), best, before)))
    final = pack(best, law(argument, f, start), law(argument, t, current))
    witness = give(goal, d, hyp(LT(d, suc(f))), final)
    return mod.finish(gens([f, y, t], intros([pf.f, current.f], get(found, d, lambda lt, h: cut(lt, cut(h, witness))))))


if __name__ == '__main__':
    main(prove)
