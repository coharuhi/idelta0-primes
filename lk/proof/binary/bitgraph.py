"""Comprehension with a support bound. Its graph can be read at every dyadic position."""
from polybase import *


def test(i):
    return R(i, W.Z)


def prove():
    b, z, v, i, n = vv(2620, 5)
    top = upper(b)
    missing = hyp(W.All([i], chain(dy(i), LT(b, i), -test(i))))
    dz = hyp(dy(i))
    graph = lambda a: graphbits(test, b, a)

    def take(ln, lt, dn):
        data = proj(law(previous('cube'), n, dn), 0)

        def wit(lz, g):
            def past(ge):
                return both_false(blank(i, z, dz, lt_le(lz, ge)), law(missing, i, dz, lt_le(lt, ge)))
            bits = by_cases(LT(i, n), lambda l: law(g, i, l, dz), past)
            bits = intro_all([(i, top)], intro(dz.f, bits))
            body = pair(lt_trans(lz, ln), bits)
            # Change the bound variable to the one used by graphbits.
            body = pair(proj(body, 0), gen(V(2611), at(proj(body, 1), V(2611))))
            return give(Bex(z, top, graph(z)), z, lt_trans(lz, ln), body)
        return get(data, z, wit)
    exists = powerabove(b, n, take)
    g = hyp(graph(z))

    def far(ge):
        less = lt_trans(at(D.gt, b), add_pos_left(suc(b), at(D.zgt, b)))
        return both_false(blank(i, z, dz, lt_le(proj(g, 0), ge)), law(missing, i, dz, lt_le(less, ge)))
    reading = gens([z, i], intros([g.f, dz.f], by_cases(LT(i, top), lambda l: law(proj(g, 1), i, l, dz), far)))
    gv = hyp(graph(v))
    both = combine_iff(law(reading, z, i, g, dz), reflect(law(reading, v, i, gv, dz)))
    required = intro_all([(i, upper(add(z, v)))], intro(dz.f, both))
    unique = gens([z, v], intros([g.f, gv.f], law(proj(previous('ceiling'), 1), z, v, gen(V(2615), at(required, V(2615))))))
    return gen(b, intro(missing.f, pack(exists, reading, unique)))


if __name__ == '__main__':
    main(prove)
