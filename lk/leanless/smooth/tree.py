"""Primitive LK for rounded interval trees under the WPHP seed budgets."""
from leanless.smooth.numeric import *
from leanless.smooth.select import Select


def build(depth=15,name='tree'):
    S=iteration(depth,name,Select)
    c,w=vs(963,2)
    S.begin_tree(c,w,S.precision).endpoints().join().rates().canonical(S.u)
    raw=close(S.inputs,S.hypotheses,S.reorganize())
    package=reuse.copy(ROOT/'supply')
    return frame_use(raw,package,depth,S.universal)


if __name__=='__main__':finish(build(int(sys.argv[1])))
