"""Audit stage windows, public addresses and sampled hits."""
from audit_joined import Audit as Previous
from audit_windows import Windows
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.windows=Windows(self)
        self.windows.n=self.L

    def parameters(self):
        return [*super().parameters(),self.windows.pitch,self.windows.stages]

    def inputs(self):
        w=self.windows
        last=self.add(self.mul(self.J,w.pitch),self.w)
        count=self.mul(self.double(self.inc(self.J)),self.inc(self.w))
        return [*super().inputs(),self.le(last,self.H),self.le(count,self.p)]

    def window(self,post):return self.windows

    def description(self,post):
        w=self.window(post)
        j,t,r,z,u=self.variables(7452,5)
        stage=self.inc(j) if post else j
        slot=self.slot(j,t,post)
        f=self.add(self.mul(self.L,slot),r)
        actual=self.rel(self.add(w.testbase,f),z)
        ask=w.test_mask(j,stage,t,r,z)
        samples=w.test(w.steps,f,self.zero,u,'plain')
        link=w.iff(self.rel(self.address(slot,u),r),samples)
        tests=self.every(z,self.X,w.iff(actual,ask))
        table=self.every(u,self.P,link)
        row=self.every(r,self.L,self.both(tests,table))
        return self.every(j,self.J if post else self.inc(self.J),self.every(t,self.inc(self.w),row))

    def premises(self,row):return self.hypotheses(row)[3:]

    def word_inputs(self,score):
        w=self.windows
        z=w.V(7450)
        first=self.every(z,self.X,self.rel(self.add(w.stages,self.zero),z))
        return [*super().word_inputs(score)[:-2],first,self.description(False),self.description(True)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
