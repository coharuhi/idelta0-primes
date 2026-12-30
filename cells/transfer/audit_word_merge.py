"""Both reference obligations now ask only for a pointwise score implication."""
from audit_competitor_merge import Audit as Previous
import sys


class Audit(Previous):
    def numerical(self):
        size=self.mul(self.little.b,self.inc(self.slot_bits))
        goal=self.le(size,self.mul(self.column_width(),self.cols))
        return [*super().numerical(),self.change(goal,self.choices)]

    def obligations(self,o):
        u,t=self.variables(6413,2)
        cmp=self.every(t,self.n,self.imp(self.cell(o,t,self.zero),self.cell(o,t,u)))
        rule=self.close([],[self.lt(self.zero,u),self.target(o,u)],cmp)
        return self.every(u,self.codes,rule)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().verify(sys.argv[1])
