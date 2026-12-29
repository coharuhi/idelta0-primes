"""Primitive LK for flat simultaneous averages under the actual seed budget."""
from leanless.smooth.numeric import *


def build(depth=15):
    S=iteration(depth,'flat')
    raw=close(S.inputs,S.hypotheses,S.final)
    package=reuse.copy(ROOT/'supply')
    final=frame_use(raw,package,depth)
    finish(final)


if __name__=='__main__':build(int(sys.argv[1]))
