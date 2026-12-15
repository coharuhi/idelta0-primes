"""Export the previous rank predecessor with its exact multiplicative factor."""
import ranks as RK
from ranks import *
import emit_lk


if __name__ == '__main__':
    init(sys.argv[1])
    out = gens([RK.h, RK.B, RK.m], intros(conditions()[:3], predecessor(True)))
    emit_lk.finish(sys.argv[1], out)
