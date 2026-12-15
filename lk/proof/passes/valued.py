"""Read the constant-root characterization as the full-interval rounded average."""
from indexed import *


def prove():
    h, b, u, r, n, c, word, L0 = vv(2290, 8)
    x, t = V(2362), V(2368)
    p, v = vv(3160, 2)
    d, l = V(2358), V(2357)
    Z, O = W.Z, W.O
    inputs = [h, b, u, r, n, c]
    guards, proof = open0(at(reuse.copy('rootavg'), *inputs), 6)
    pn = hyp(LT(Z, n))
    total, uniq, _, _ = split(proof, 4)

    def rate(l, d, v):
        raw = end(end(at(total, l, d).f))
        return W.sub(cut_bex(raw), W.expr[raw][1], v)
    observed = apply(at(total, Z, n), pn, same_le(Y.zero_l(n)))

    def claim(x, t):
        aligned = Bex(l, n, AND(item(n, d, x, l), rate(l, d, t)))
        return Bex(d, suc(n), AND(read(word, L0, d), aligned))
    root = hyp(Ball(x, n, W.A(t, IF(claim(x, t), EQ(t, p)))))
    full = hyp(read(word, L0, n))

    def found(lv, data):
        location0 = point(n, n, Z, Z, Z, pn, pa(15, Z), H(flip(Y.zero_l(n)), pn), flip(pa(9, n)))
        pair0 = Bex(l, n, AND(item(n, n, Z, l), rate(l, n, v)))
        block = give(pair0, Z, pn, pair(location0, data))
        evidence = give(claim(Z, v), n, at(D.gt, n), pair(full, block))
        e = use(at(inst(root, Z, pn), v), evidence)
        return rw(e, lambda a: rate(Z, n, a), data)
    price = gens([word, L0, p], intros([full.f, root.f], get(observed, v, found)))
    single = gens([p, v], intros([rate(Z, n, p), rate(Z, n, v)], apply(at(uniq, Z, n, p, v), pn, hyp(rate(Z, n, p)), hyp(rate(Z, n, v)))))
    exact = apply(at(reuse.copy('fixedrate'), *inputs), *map(hyp, guards), pn)
    return gens([*A.pars, *inputs], intros([*guards, pn.f], pack(observed, single, price, exact)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
