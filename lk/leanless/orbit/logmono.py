"""An ordinary LK proof from the graph equations for the binary logarithm."""
from common import *
from functools import cache
import polynomial as P
import sys

def build(path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    import lengths as lg
    lg.setup_lengths()
    W.finish(intros(lg.log_axioms(),lg.mono))

if __name__=='__main__':build(sys.argv[1])
