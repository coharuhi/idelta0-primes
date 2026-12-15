"""One diagonal message and one seed list are fixed for the entire pass."""
from firststep import *
import firststep as F


def constants():
    return [*F.arith, F.J, F.s0, F.word, F.amount, *F.coarse, F.c]


def deploy(source):
    args = [*F.base0, F.q, F.J, F.c, F.s0, F.word, *F.coarse]
    return gens(constants(), at(source, *args))


def run():
    return deploy(expand.copy('constantframe', insert_hard(choose_hard()), colname))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(run())
