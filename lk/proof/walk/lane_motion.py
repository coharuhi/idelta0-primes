"""Turn bits of an exact move into two full polynomial identities."""
from geometry import *


def prove(reads, toggles, ops):
    z, t, x, y, u, v = vv(1956, 6)
    inside = proj(reads, 0)

    def motion(k, odd):
        old = hyp(wide_lane(z, x, odd))
        other = hyp(wide_lane(z, y, not odd))
        new = hyp(wide_lane(t, u, odd))
        moved0 = hyp(exact(k, z, t))

        def compare(i, di):
            mask0 = use(side(by_move(law(toggles, z, y, i, di), k), odd), other)
            j = coord(i, odd)
            point = law(moved0, j, side_dy(products, i, di, odd))
            a = join(law(new, i, di), point)
            b = law(old, i, di)
            if not active_at(k, odd):
                return boole(iff(bit(i, u), bit(i, x)), [bit(i, u), bit(i, x), bit(j, z), mask(k, j, z)], a, b, mask0)
            return join(a, xor_lift(reflect(b), mask0))
        if not active_at(k, odd):
            proof = extensional(u, x, compare)
        else:
            w = amount(k, y)
            supply, read, _ = op(ops, x, w)[0]

            def take(_, g):
                def match(i, di):
                    return join(compare(i, di), reflect(law(read, v, i, g, di)))
                e = extensional(u, v, match)
                return rw(flip(e), lambda b: polyadd(x, w, b), g)
            proof = get(supply, v, take)
        return intros([moved0.f, old.f, other.f, new.f], proof)
    products = Y.products()
    return gens([z, t, x, y, u], pack(*(pair(motion(k, False), motion(k, True)) for k in moves)))


if __name__ == '__main__':
    certify(prove)
