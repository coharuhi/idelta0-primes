"""Reducing an exact coordinate gives the same answer as applying its letter after reduction."""
from geometry import *


def prove(links, ops, residues):
    f, m, l, x, y, u, r, s, t, w = vv(1977, 10)
    hf = hyp(lead(f, m))
    lr, ls, lt = map(hyp, [LT(r, m), LT(s, m), LT(t, m)])
    rx, ry, ru = map(hyp, [rem(f, x, r), rem(f, y, s), rem(f, u, t)])
    reflex, reduce0, step, plus, transport = split(law(links, f, m, hf), 5)
    unique = split(law(residues, f, m, hf), 5)[1]
    first = law(reduce0, x, r, lr, rx)
    second = law(reduce0, y, s, ls, ry)

    def added(k):
        a, b = amount(k, y), amount(k, s)
        if k >= 12:
            link = at(reflex, a)
        else:
            link = second
            for i in range(distance(k)):
                link = law(step, moved(y, i), moved(s, i), link)

        def take(lw, hit):
            same = law(plus, x, r, a, b, u, w, first, link, hyp(polyadd(x, a, u)), hit)
            tag = law(transport, u, w, t, same, lt, ru)
            return give(reduced_sum(f, r, b, t), w, lw, pair(hit, tag))
        return get(op(ops, r, b)[0][0], w, take)
    update = {k: added(k) for k in moves[1:]}
    plain = law(unique, x, t, r, lt, lr, rw(hyp(EQ(u, x)), lambda a: rem(f, a, t), ru), rx)

    def one(k, odd):
        data = hyp(category(l, k))
        facts = split(data, 8)
        opts = mask_options(l, s, odd)

        def target(i):
            result = EQ(t, r)
            for c, b in reversed(opts[i:]):
                result = branch(c, reduced_sum(f, r, b, t), result)
            return result

        def choose(i):
            if i == 4:
                return plain
            idx = 2 * i + int(odd)
            c, b = opts[i]
            if k == idx + 8:
                return impose(True, facts[idx], update[k], target(i + 1))
            return impose(False, facts[idx], choose(i + 1), reduced_sum(f, r, b, t))
        result = choose(0)
        assert result.f == channel(f, l, r, s, t, odd)
        return intros([data.f, lane_step(k, x, y, u, odd)], result)
    hs = [hf.f, lr.f, ls.f, lt.f, rx.f, ry.f, ru.f]
    return gens([f, m, l, x, y, u, r, s, t], intros(hs, pack(*(pair(one(k, False), one(k, True)) for k in moves))))


if __name__ == '__main__':
    certify(prove)
