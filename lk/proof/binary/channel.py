"""One coordinate of a quotient-ring letter. The other input coordinate is unchanged during its computation."""
from divtools import DivDomain
from residue import rem
from program import *


def reduced_sum(f, x, w, t):
    v = V(3734)
    return Bex(v, upper(add(x, w)), AND(polyadd(x, w, v), rem(f, v, t)))


def mask_options(l, y, odd):
    return [(EQ(l, num(i + int(odd))), w) for i, w in [(8, twice(twice(y))), (10, twice(y)), (12, W.O), (14, twice(W.O))]]


def branch(c, p, q):
    return AND(IF(c, p), IF(-c, q))


def channel(f, l, x, y, t, odd):
    rule = EQ(t, x)
    for c, w in reversed(mask_options(l, y, odd)):
        rule = branch(c, reduced_sum(f, x, w, t), rule)
    return rule


def functional(m, F):
    u, v = vv(3735, 2)
    return AND(Bex(u, m, F(u)), every([(u, m), (v, m)], [F(u), F(v)], EQ(u, v)))


def fixed(m, x, lx):
    u, v = vv(3735, 2)
    ex = give(Bex(u, m, EQ(u, x)), x, lx, refl(x))
    return pair(ex, intro_all([(u, m), (v, m)], intros([EQ(u, x), EQ(v, x)], trans(hyp(EQ(u, x)), flip(hyp(EQ(v, x)))))))


def conditional(m, c, F, G, p, q):
    u, v, t = vv(3735, 3)

    def rule(t):
        return branch(c, F(t), G(t))

    def select(index, h):
        total, one = split(q if index else p)

        def prove(lt, raw):
            other = F(t) if index else G(t)
            active, absent = intro(h.f, raw), intro(-h.f, absurd(h, hyp(-h.f), other))
            result = pair(absent, active) if index else pair(active, absent)
            return give(Bex(u, m, rule(u)), t, lt, result)

        def get0(i):
            return use(proj(hyp(rule(i)), index), h)
        args = [(u, m), (v, m)]
        equal = apply(many(one, *slots0(args)), get0(u), get0(v))
        return pair(get(total, t, prove), intro_all(args, intros([rule(u), rule(v)], equal)))
    return by_cases(c, lambda h: select(0, h), lambda h: select(1, h))


def prove():
    mod = DivDomain()
    residues = mod.prior('residue')
    f, m, l, x, y, w, a, b, r = vv(3738, 9)
    from leading import lead
    hf = hyp(lead(f, m))
    lx = hyp(LT(x, m))
    avail, one, *_ = split(law(residues, f, m, hf), 5)

    def sums(w):
        u, v = vv(3735, 2)

        def F(t):
            return reduced_sum(f, x, w, t)
        full, _, unique = op(mod.ops, x, w)[0]

        def fill(la, add0):
            def take(lr, tag):
                return give(Bex(u, m, F(u)), r, lr, give(F(r), a, la, pair(add0, tag)))
            return get(at(avail, a), r, take)
        total = get(full, a, fill)

        def compare(_, p, __, q):
            first, ma = split(p)
            second, mb = split(q)
            e = law(unique, a, b, first, second)
            return law(one, a, u, v, hyp(LT(u, m)), hyp(LT(v, m)), ma, rw(flip(e), lambda z: rem(f, z, v), mb))
        eq0 = get(hyp(F(u)), a, lambda *ar: get(hyp(F(v)), b, lambda *bs: compare(*ar, *bs)))
        return pair(total, intro_all([(u, m), (v, m)], intros([F(u), F(v)], eq0)))
    generic = gen(w, sums(w))

    def build(odd):
        def loop(opts):
            if not opts:
                return (lambda t: EQ(t, x)), fixed(m, x, lx)
            (c, w), *rest = opts
            G, q = loop(rest)

            def F(t):
                return reduced_sum(f, x, w, t)
            return (lambda t: branch(c, F(t), G(t))), conditional(m, c, F, G, at(generic, w), q)
        F, p = loop(mask_options(l, y, odd))
        assert p.f == functional(m, lambda t: channel(f, l, x, y, t, odd))
        return p
    return mod.finish(gens([f, m, l, x, y], intros([hf.f, lx.f], pair(build(False), build(True)))))


if __name__ == '__main__':
    main(prove)
