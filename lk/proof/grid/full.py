"""Conjoin the two cached proofs, without a theorem import rule."""
import slots as S
from slots import *
import sys
sys.setrecursionlimit(100000)


def proof():
    d = V(3811)
    vals, lines = (at(S.unpacked(name), d) for name in ('cells32', 'lines32'))
    args = []
    for i in range(2):
        test = -W.expr[vals.f][1]
        args.append(test)
        vals = use(vals, hyp(test))
        lines = use(lines, hyp(test))
    return gen(d, intros(args, pair(vals, lines)))


if __name__ == '__main__':
    S.init_slots(sys.argv[1])
    W.finish(S.theorem(proof()))
