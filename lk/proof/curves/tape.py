"""Arithmetic random-access words from the rank frame used in the count proofs."""
from field import *
import blocks as bl
import ranks as A0
import places as F


def init_tape(path):
    A0.init(path)
    bl.setup()
    W.subst_lemma = cache(W.subst_lemma)
    P.init()


def total():
    i, z, v = bl.i, bl.z, bl.x
    u = V(830)

    def slot(lu, au):
        def got(lt, val):
            return give(Bex(v, bl.B, bl.read(z, i, v)), v, lt,
                        give(bl.read(z, i, v), u, lu, pair(au, val)))
        return get(use(at(D.de, u, z), F.positive(au)), v, got)
    h = bl.h
    exists = inst(F.exist, i, hyp(LT(i, suc(h))))
    return intro_all([(z, bl.K), (i, suc(h))], get(exists, u, slot))


def closure(p):
    return gens([bl.h, bl.B, bl.U, bl.VV], intros(A0.conditions(), p))


def prove():
    frame = A0.frame()
    facts = F.prove()
    result = pack(*facts, total())
    for f in frame:
        result = cut(f, result)
    return closure(result)


if __name__ == '__main__':
    init_tape(sys.argv[1])
    W.finish(prove())
