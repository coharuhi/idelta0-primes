"""Audit an incidence table defined from the bounded entry relation."""
from audit_child_row import ChildMap
from audit_enumeration import Enumeration,Audit as Previous,read_count
from audit_packing import Statement
import sys


class Register:
    def image(self,k,h):
        c,i=self.variables(8065,2)
        return self.some(c,self.q,self.some(i,self.K,self.board.entry(k,c,i,h)))

    def reading(self,h,s):return self.rel(self.add(self.read_base(),h),s)

    def edge(self,s,k):
        c,i,h=self.variables(8067,3)
        kind=self.either(self.eq(s,self.add(self.S,c)),self.both(self.lt(s,self.S),self.reading(h,s)))
        body=self.both(self.board.entry(k,c,i,h),kind)
        return self.some(c,self.q,self.some(i,self.K,self.some(h,self.board.N,body)))

    def readable(self):
        h,u,d,e=self.variables(8083,4)
        def at0(v):return self.reading(h,self.add(self.mul(u,self.q),v))
        only=self.every(e,self.q,self.imp(at0(e),self.eq(e,d)))
        hit=self.some(d,self.q,self.both(at0(d),only))
        return self.every(h,self.board.N,self.every(u,self.P,hit))


class Audit(Register,ChildMap,Previous):
    def __init__(self):
        super().__init__()
        self.q=self.sq(self.K)
        self.S=self.mul(self.P,self.q)
        self.M,self.addr=self.variables(8093,2)

    def read_base(self):return self.addr

    def claim(self,part):
        first,second,rest=self.unpair(part,3)
        self.cell.read_count(first)
        graph=read_count(self,self.cell,second)
        self.board=Enumeration(self,self.rows,graph)
        own,freq=Statement.requirements(self)[:2]
        c,=self.variables(8092,1)
        child=self.add(self.mul(self.b,self.q),c)
        side=self.correspondence(self.x,child,self.t,self.add(self.S,c))
        matches=self.every(c,self.q,side)
        ready=self.conj(self.le(self.M,self.limit),self.functional(),self.injective(),own,
                        matches,self.imp(self.readable(),freq))
        final=graph(self.board.limit,self.M,self.x,self.b,self.t)
        result=self.every(self.M,self.B,self.imp(final,ready))
        assert rest==self.close([self.x,self.b,self.t,self.addr],self.frame(),result)
        print('Ownership, injectivity, correspondence and inheritance of unique readings confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
