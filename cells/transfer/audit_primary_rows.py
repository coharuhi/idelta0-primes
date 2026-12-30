"""Recognize the primitive row counter and its evaluation as degree."""
from audit_packing import Statement
from audit_primary_facts import Incidence
from audit_binary_field import renamed
import sys


class Audit(Statement):
    def __init__(self):
        super().__init__()
        self.v,=self.variables(4180,1)
        self.poly=Incidence(self,*self.variables(3860,2))
        self.place=self.poly.bits.place
        self.width=self.double(self.P)

    def parameters(self):return [self.v]
    def inputs(self):return [self.le(self.double(self.one),self.p),self.place(self.v,self.p)]

    def mark(self,g,j):return renamed(self,self.poly.mark(self.p,g,j))

    def claim(self,part):
        laws,exact=self.pair(part)
        g,=self.variables(4146,1)
        weight=lambda j,y:self.bit(self.mark(g,j),y)
        row=self.counter('primary divisors',laws,[g],self.width,self.one,weight)
        g,=self.variables(4147,1)
        k,x=self.variables(4133,2)
        gs=[self.lt(self.zero,g),self.lt(g,self.double(self.p)),self.poly.leading(g,k)]
        read=self.every(x,self.B,self.imp(row(self.width,x,g),self.place(x,k)))
        assert exact==self.all(g,self.every(k,self.inc(self.p),self.close([],gs,read)))
        print('The row count has the leading monomial as its binary place.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
