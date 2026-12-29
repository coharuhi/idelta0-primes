"""Check the quantifier order for the operational rows and the public tests."""
from audit_geometry import Audit as Previous
from copy import copy
import sys


class Audit(Previous):
    def parameters(self):return [*super().parameters(),*self.variables(6810,2)]

    def long_entry(self,k,h,y):
        point=self.ledger(k,self.add(k,self.P),self.mul(y,self.P),self.long_offset(h,y))
        return self.every(y,self.p,point)

    def premises(self,row):
        table=copy(self)
        table.mark,table.long_mark=self.variables(6810,2)
        i,g,k,y,h=self.variables(6812,5)
        U=self.codes
        v=self.double(self.one)
        def entry(second):
            l,r=(self.add(self.inc(g),v),self.inc(g)) if second else (g,self.add(g,v))
            o=self.short_offset(i,h,second)
            good=self.both(self.seen(self.inc(i),h),self.ledger(l,r,self.zero,o))
            return self.some(h,U,good)
        ok=self.imp(table.seen(self.inc(i),g),self.both(entry(False),entry(True)))
        brief=self.every(i,self.steps,self.every(g,U,ok))
        covered=self.some(h,U,self.both(self.rel(self.long_mark,h),self.long_entry(k,h,y)))
        full=self.every(k,U,self.imp(self.rel(table.long_mark,k),covered))
        return [*table.hypotheses(row),*table.structure(),*table.bridges(),brief,full]


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
