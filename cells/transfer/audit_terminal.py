"""Audit the endpoint using only the actual digit and quotient labels."""
from audit_ordered import Audit as Previous
from audit_last_digit import Digit
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.last=Digit(self)
        self.last.q=self.q

    def inputs(self):return [*super().inputs(),self.last.top_digit()]

    def premises(self,row):
        self.row_graph=row
        return []

    def support(self,d):
        r,l,v,s=self.variables(4864,4)
        counts=self.le(self.K,self.add(l,r))
        labels=self.every(s,l,self.fresh(v,s,self.A))
        enough=self.conj(self.le(self.sq(r),d),counts,labels)
        return self.some(r,self.K,self.some(l,self.inc(self.K),self.some(v,self.X,enough)))

    def at_end(self):
        y,d=self.variables(7535,2)
        hit=self.rel(self.add(self.windows.stages,self.J),y)
        rule=self.close([],[self.last.digit(self.J,y,d),hit],self.support(d))
        return self.every(y,self.X,self.every(d,self.q,rule))

    def word_inputs(self,score):
        return [*super().word_inputs(score),self.at_end()]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
