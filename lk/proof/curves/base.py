from level import *


def prove():
    h = conj(*table().values())
    return intro(h, Base(hyp(h)).prove())


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
