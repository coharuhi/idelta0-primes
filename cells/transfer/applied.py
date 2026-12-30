"""Specialize the entire frame lemma with one cut."""
from joint import prove
from short import *


class Applied(Sums):
    def specialize_frame(self,source,terms):
        return lambda *guards:self.discharge_frame(source,terms,guards)

    def discharge_frame(self,source,terms,guards):
        f=source.f
        path=[]
        for t in terms:
            op,x,g=W.expr[-f]
            assert op=='E' and f<0
            path.append((-f,t))
            f=-W.sub(g,x,t)
        for p in guards:
            op,g,out=W.expr[f]
            assert op=='|' and f>0 and g==-p.f
            f=out
        # The dual of the nested implications is a conjunction.
        # Prove it under the negation of the final result.
        negative=pack(*guards,hyp(-f))
        for target,t in reversed(path):
            negative=choose(target,t,negative)
        return prove_by_contra(-f,source,negative)


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
