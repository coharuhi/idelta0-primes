"""Output equations for polynomial multiplication, including zero on either side."""
from polybase import *


def prove():
    x, y, z, w, v = vv(2670, 5)
    O, Z = W.O, W.Z
    ops = previous('polyops')

    def read(a, b, c, g, i, di, k=1):
        return law(op(ops, a, b)[k][1], c, i, g, di)

    def zero(a, b):
        g = hyp(polymul(a, b, z))

        def compare(i, di):
            empty = blank(i, Z, di, proj(di, 0))
            void = law(proj(at(previous('coefficient'), a, b), 0), i, di, L(eq(Z, mul(a, b)), proj(di, 0)))
            return join(read(a, b, z, g, i, di), both_false(void, empty))
        return gen(z, intro(g.f, extensional(z, Z, compare)))
    g = hyp(polymul(x, y, z))

    def append(odd):
        b = make(y, odd)
        h = hyp(polymul(x, b, w))
        f = hyp(polyadd(twice(z), x, v))
        new = v if odd else twice(z)
        one = proj(proj(at(previous('coefficient'), x, b), 1), 0)
        low = join(read(x, b, w, h, O, Y.dy_one()), one)
        rhs = bit(O, v) if odd else bit(O, twice(z))
        facts = [lowbit(y, odd), lowbit(z, False)]
        if odd:
            facts.append(read(twice(z), x, v, f, O, Y.dy_one(), 0))
        result = boole(iff(AND(bit(O, x), bit(O, b)), rhs), [bit(O, x), bit(O, b), bit(O, twice(z)), rhs], *facts)

        def higher(i, di):
            j = twice(i)
            dj = dbl(i, di)
            link = proj(law(previous('horner_bits'), x, y, i, di), int(odd))
            mid = join(read(x, b, w, h, j, dj), link)
            changed = join(highbit(z, False, i, di), read(x, y, z, g, i, di))
            if odd:
                changed = join(read(twice(z), x, v, f, j, dj, 0), xor_lift(changed, same_bit(bit(j, x))))
            return join(mid, reflect(changed))
        end = by_bits(w, new, join(low, result), higher)
        if odd:
            return gens([w, v], intros([h.f, f.f], end))
        return gen(w, intro(h.f, end))
    return gen(x, pack(zero(x, Z), zero(Z, x), gens([y, z], intro(g.f, pair(append(False), append(True))))))


if __name__ == '__main__':
    main(prove)
