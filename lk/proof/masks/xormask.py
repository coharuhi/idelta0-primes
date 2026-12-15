"""XOR with an arbitrary bounded prescription permutes every dyadic interval."""
from bitappend import *
from permute import perm
from fourguesses import truthproof
import inst as expand


def xor(p, q):
    return -iff(p, q)


def graph(n, f, x, y):
    j = V(2450)
    return Ball(j, n, IF(Y.dy(j), iff(bit(j, y), xor(bit(j, x), f(j)))))


def prove():
    n = V(2140)
    x, y, v = vv(2126, 3)
    j = V(2450)

    def mask(t):
        return R(t, W.Z)

    def hit(a, b):
        return graph(n, mask, a, b)

    def change(a, b):
        return xor(bit(a, x), mask(a)) if b == W.Z else R(a, b)
    dy = hyp(Y.dy(n))
    total, ext = split(use(at(expand.copy('cube', change), n), dy))
    lx, ly, lv, lj = [hyp(LT(t, n)) for t in (x, y, v, j)]
    dj = hyp(Y.dy(j))

    def sym(p, a, b):
        seen = use(inst(p, j, lj), dj)
        cases0 = [bit(j, a), bit(j, b), mask(j)]
        target = iff(bit(j, a), xor(bit(j, b), mask(j)))

        def loop(data):
            if len(data) < 3:
                def step(u):
                    return loop([*data, u])
                return by_cases(cases0[len(data)], step, step)
            truth = {h.f: h for h in data}
            valid, pr = truthproof(target, truth)
            if valid:
                return pr
            false, q = truthproof(seen.f, truth)
            assert not false
            return absurd(seen, q, target)
        return intro_all([(j, n)], intro(dj.f, loop([])))

    def side(reverse):
        def step(p, a, b):
            return sym(p, a, b) if reverse else p

        def select(ly, eq):
            return give(Bex(y, n, hit(y, x) if reverse else hit(x, y)), y, ly, step(eq, x, y))
        exists = intro_all([(x, n)], get(total, y, select))
        f = hyp(hit(y, x) if reverse else hit(x, y))
        g = hyp(hit(v, x) if reverse else hit(x, v))
        a = use(inst(step(f, y, x), j, lj), dj)
        b = use(inst(step(g, v, x), j, lj), dj)
        bits = intro_all([(j, n)], intro(dj.f, combine_iff(a, reflect(b))))
        unique = use(many(ext, (y, ly), (v, lv)), bits)
        law = intro_all([(x, n), (y, n), (v, n)], intros([f.f, g.f], unique))
        return pair(exists, law)
    out = pair(side(False), side(True))
    assert out.f == perm(n, hit)
    return gen(n, intro(dy.f, out))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
