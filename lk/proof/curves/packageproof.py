"""Insert the field proof into the curve, sign, trace and counting proofs.
The new goal assumes local operation charts, with no field-law hypothesis."""
from field import *
from tower import path
import reuse
import ranks as A0
import smooth as S


def prove():
    h, q, U, m = vv(0, 4)
    A0.h, A0.B, A0.U, A0.m, A0.O, A0.Z = h, q, U, m, W.O, W.Z
    S.Z, S.O, S.a, S.c, S.k = W.Z, W.O, V(240), V(241), V(242)
    level = use(at(reuse.copy('parity'), suc(q)), hyp(path(suc(q))))
    large = use(inst(level, q, at(D.gt, q)), hyp(mark(q)))
    good_, dy, par = split(large, 3)
    laws, half = split(good_)
    curves = use(at(reuse.copy('curves'), q), laws)
    c = V(1140)
    signs = reuse.copy('signs')

    def signature(lt, info):
        twice_c, missing = split(info)
        match = apply(at(signs, q, c), laws, par, lt, twice_c)
        return give(Bex(c, q, AND(info.f, match.f)), c, lt, pair(info, match))
    character = get(half, c, signature)
    small, succ_, _, rank = A0.conditions()

    def insert(name):
        return apply(at(reuse.copy(name), h, q, U, m), hyp(small), hyp(succ_), dy, hyp(rank), laws)
    eval_ = insert('horner')
    roots = insert('shortlist')
    conclusion = pack(dy, laws, par, curves, character, eval_, roots)
    return gens([h, q, U, m], intros([path(suc(q)), mark(q), small, succ_, rank], conclusion))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
