"""Replace product, degree and root tables by operations and Horner scans."""
from packed_merge import main,packed
from stage_merge import tune
import sys


def algebraic(base):
    from algebra_rows import Algebra
    class WithField(Algebra,packed(base)):pass
    return WithField


def finish_algebra(C,p):
    from algebra_rows import AlgebraTuning
    return tune(C,p,factory=AlgebraTuning)


if __name__=='__main__':main(*sys.argv[1:],extend=algebraic,finalize=finish_algebra)
