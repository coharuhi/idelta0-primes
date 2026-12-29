"""One independent index for selecting the test in the canonical tree."""
from leanless.smooth.tree import *
from leanless.smooth import counter


def indexed(depth=15):
    counter.slots=11
    core=build(depth,'index')
    return gen(V(4031),core)


if __name__=='__main__':finish(indexed(int(sys.argv[1])))
