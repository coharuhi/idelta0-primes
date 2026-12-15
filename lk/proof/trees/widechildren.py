"""The two legal child suffixes in the full-length pass."""
from metered import *
from halves import boole, change, neq
from advance import or1, or2
from coordinate import move
import metered as M2


def slot(i, r):
    return position0(BB.place(i, r), BB.params[:-1], [*S.physical, *S.coarse])


def suffix(y, i):
    v = V(2741)
    return Bex(v, S.coarse[2], conj(Y.dy(v), slot(i, v), bit(v, y)))


def edits(k, y, f, flag):
    i = V(3074)
    return Ball(i, S.n, AND(IF(EQ(i, k), iff(suffix(f, i), flag)), IF(LT(k, i), iff(suffix(f, i), suffix(y, i)))))


def guards0(pre):
    return pre[27:31] + pre[13:24] + [pre[46]]


def prove():
    n, u = S.n, S.coarse[2]
    k, d, z, w, y = vv(3170, 5)
    i, j, r = V(3074), V(3175), V(3176)
    frame = [position0(f, BB.params, [*S.physical, *S.coarse, S.n]) for f in BB.required]
    each, one, distinct = split(apply(at(proj(at(reuse.copy('slotlaws'), *S.physical), 1), *S.coarse, n), *map(hyp, frame)), 3)
    lk, ld, place, flip0, tail0 = map(hyp, [LT(k, n), LT(d, u), slot(k, d), change(u, d, z, w), OR(EQ(z, y), EQ(suc(k), n))])
    li = hyp(LT(i, n))

    def same(i, li, j, lj, r, lr, a, b):
        return apply(many(one, (i, li), (j, lj), (r, lr)), a, b)

    def is_d(lj, pr):
        return move(same(k, lk, j, lj, d, ld, proj(pr, 1), place), Y.dy, proj(pr, 0))
    dd = get(inst(each, k, lk), j, is_d)

    def single(a, i, li, j, lj, dj, loc):
        def found(lr, proof):
            _, read0, bit0 = split(proof, 3)
            return move(same(i, li, r, lr, j, lj, read0, loc), lambda t: bit(t, a), bit0)
        return equiv(suffix(a, i), bit(j, a), get(hyp(suffix(a, i)), r, found),
                        give(suffix(a, i), j, lj, pack(dj, loc, hyp(bit(j, a)))))

    def read_at(a):
        return single(a, k, lk, d, ld, dd, place)
    e = EQ(d, d)
    toggle = use(inst(flip0, d, ld), dd)
    zi, wi = bit(d, z), bit(d, w)
    no, yes = EQ(W.Z, W.O), EQ(W.O, W.O)

    def after(a):
        later = hyp(LT(k, i))
        here = EQ(z, y)
        last = EQ(suc(k), n)
        low = left(hyp(last), D.discard(k, i, later))
        same_y = move(hyp(here), lambda x: iff(suffix(z, i), suffix(x, i)), equiv(suffix(z, i), suffix(z, i), hyp(suffix(z, i)), hyp(suffix(z, i))))
        link = cases(tail0, same_y, absurd(low, li, same_y.f))
        if a == z:
            return link

        def at_i(lj, data):
            dj, loc = split(data)
            chosen = hyp(EQ(j, d))
            clash = apply(many(distinct, (i, li), (k, lk), (d, ld)), move(chosen, lambda x: slot(i, x), loc), place)
            far = prove_by_contra(chosen.f, clash, neflip(neq(later)))
            fl = use(inst(flip0, j, lj), dj)
            now = boole(iff(bit(j, w), bit(j, z)), [bit(j, w), bit(j, z), chosen.f], fl, far)
            old = single(z, i, li, j, lj, dj, loc)
            new = single(w, i, li, j, lj, dj, loc)
            return combine_iff(combine_iff(new, now), reflect(old))
        return combine_iff(get(inst(each, i, li), j, at_i), link)
    links = [after(a) for a in (z, w)]

    def switch(branch):
        def changed(a, flag):
            proof = boole(iff(bit(d, a), flag), [zi, wi, e, flag], toggle, refl(d), branch, refl(W.O) if flag == yes else neq(H(Y.zero_l(W.O), at(D.gt, W.Z))))
            match = combine_iff(read_at(a), proof)
            eq = hyp(EQ(i, k))
            value = move(flip(eq), lambda t: iff(suffix(a, t), flag), match)
            return intro_all([(i, n)], pair(intro(eq.f, value), intro(LT(k, i), links[a == w])))
        if branch.f == zi:
            return pair(changed(w, no), changed(z, yes))
        return pair(changed(z, no), changed(w, yes))

    def config(z, w):
        return AND(edits(k, y, z, no), edits(k, y, w, yes))
    res = by_cases(zi, lambda b: or2(config(z, w), switch(b)), lambda b: or1(switch(b), config(w, z)))
    rule = gens([k, d, z, w, y], intros([h.f for h in [lk, ld, place, flip0, tail0]], res))
    return gens(B1.allargs, intros(frame, pair(each, rule)))


if __name__ == '__main__':
    U2.setup(sys.argv[1])
    S.g = vv(2919, 24)
    S.n = S.g[-1]
    S.coarse = S.g[15:22]
    h, b, u, r = S.g[2:6]
    for _ in range(20):
        b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    S.physical = [h, b, u, r]
    B1.allargs = [*S.g, V(3180), V(2888), V(2889)]
    W.finish(prove())
