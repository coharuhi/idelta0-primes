from level import *


def prove():
    r, c = V(750), V(751)
    hs = [LT(c, r), EQ(twice(c), r), local_pair(r, c), field(r), miss(r, c)]
    return gens([r, c], intros(hs, Extension(r, c, *map(hyp, hs)).prove()))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
