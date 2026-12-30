"""One local contradiction with the two degree estimates proved by division."""
from conflict import Combined
from rank_roots import *


class Division(RankRoots,Combined):
    def __init__(self,C):
        C.codes=V(6409)
        C.factors=getattr(self,"roots_type",Roots)(C,V(6101),V(6302))
        Combined.__init__(self,C)

    def criteria(self):
        F=self.C.factors
        return [F.empty,F.factor,*super().criteria()]

    def all_args(self):
        F=self.C.factors
        return [*super().all_args(),F.degree,F.zeros]


def prove(C):
    t=Division(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:])
