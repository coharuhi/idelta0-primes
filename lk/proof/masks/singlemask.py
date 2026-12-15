"""XOR with one dyadic mask is the flip of exactly that bit."""
from halves import *


def prove():
    z = W.Z
    i, d, n, x, y = vv(3540, 5)
    append = reuse.copy('bitappend')
    di, dd = hyp(Y.dy(i)), hyp(Y.dy(d))

    def hit(a, g):
        return split(apply(at(append, a, z), g, proj(g, 0)), 4)
    blank = hit(i, di)[0]
    _, placed, _, preserve = hit(d, dd)
    top = rw(Y.zero_l(d), lambda x: bit(d, x), placed)

    def earlier(lt):
        same = use(inst(preserve, i, lt), di)
        no = prove_by_contra(bit(i, add(z, d)), use(proj(same, 1), hyp(bit(i, add(z, d)))), blank)
        return both_false(rw(Y.zero_l(d), lambda t: -bit(i, t), no), neq(lt))

    def equal(eq0):
        return both_true(rw(flip(eq0), lambda t: bit(t, d), top), eq0)

    def later(lt):
        no = proj(apply(at(append, i, d), di, lt), 0)
        return both_false(no, neflip(neq(lt)))
    literal = gen(i, intro(di.f, tri(i, d, earlier, equal, later)))
    mask = graph(n, lambda k: bit(k, d), x, y)
    flipped = change(n, d, x, y)

    def derive(p, q):
        k = V(2450)
        lk, dk = hyp(LT(k, n)), hyp(Y.dy(k))
        known = use(inst(hyp(p), k, lk), dk)
        value = use(at(literal, k), dk)
        goal = -W.expr[-q][2]
        goal = W.expr[W.expr[goal][2]][2]
        proof = boole(goal, [bit(k, x), bit(k, y), bit(k, d), EQ(k, d)], known, value)
        return intro_all([(k, n)], intro(dk.f, proof))
    return gens([d, n, x, y], intro(dd.f, pair(literal, equiv(mask, flipped, derive(mask, flipped), derive(flipped, mask)))))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
