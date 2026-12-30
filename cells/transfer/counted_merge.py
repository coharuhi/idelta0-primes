"""Remove both auxiliary numerical rows from the conditional derivation."""
from ranked_cells import main,ranked
import sys


def counted(base):
    from count_tests import CountTests
    from xor_shift import Transfer
    from short import D,cut,split

    class Comparison(Transfer):
        def __init__(self,owner):
            self.owner=owner
            super().__init__(owner.C,owner.bits,owner.tests,owner.L)

    class Before(Comparison):
        def target(self,dst):return self.owner.digit_count(False)
        def reached(self,dst,x):return self.owner.digit_pred(False,x)

    class After(Comparison):
        def origin(self,src):return self.owner.digit_count(True)
        def source(self,src,x):return self.owner.digit_pred(True,x)

    class Counted(CountTests,ranked(base)):
        def prepare_masks(self):
            self.prepare_arrays()
            self.rows0.counts=self.counts
            self.pair_masks=[Before(self),After(self)]
            self.by_mask=[item.lemma() for item in self.pair_masks]
            self.verified=self.verify_links()

        def merge_facts(self,j,x):
            return [*[h.f for h in self.requirements()],self.numerical_test(False,j,x),
                    self.numerical_test(True,j,x)]

        def recover_merge(self,j,lj,x,lx,lm,body):
            *conditions,first,last=split(body,6)
            small=D.from_succ(self.M,self.C.below(),lm)
            old,new=[cut(small,p) for p in self.verified]
            return [*conditions,old,new,first,last]
    return Counted


if __name__=='__main__':main(*sys.argv[1:],extend=counted)
