"""One division argument supplies the exceptional contribution at all
three uses of polynomial comparison in the moving-digit proof.
"""
from division import *
from factor_merge import Regular


class Geometry(Regular,Division):
    def __init__(self,C):
        Division.__init__(self,C)
        self.init_regular()


def prove(C):
    t=Geometry(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
