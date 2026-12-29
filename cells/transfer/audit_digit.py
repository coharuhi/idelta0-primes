"""Syntax-only audit of the two flat arrays before selecting a mask."""
from audit_packing import Statement
import sys


class Digit(Statement):
    def __init__(self):
        super().__init__()
        self.L=self.mul(self.S,self.q)
        self.old=self.add(self.S,self.q,self.mul(self.q,self.M),self.mul(self.sq(self.M),self.S))
        self.new=self.inc(self.old)

    def digits(self,block):
        k,=self.variables(4720,1)
        return self.counter('digit tests',block,[k],self.L,self.one,
                            lambda x,v:self.bit(self.rel(k,x),v))

    def test(self,a,d):
        r,=self.variables(4700,1)
        return self.some(r,self.K,self.both(self.le(self.sq(r),d),self.le(self.K,self.add(a,r))))

    def links(self,row):
        b,t,a,d=self.variables(4721,4)
        add,mul,q=self.add,self.mul,self.q
        old=self.rel(self.old,add(mul(add(mul(b,q),t),q),d))
        new=self.rel(self.new,add(mul(t,q),d))
        good=self.test(a,d)
        def focus(s,p):
            return self.every(a,self.B,self.imp(row(self.M,a,s),self.every(d,q,p)))
        return [self.every(b,self.P,self.every(t,q,focus(add(self.S,t),self.imp(old,good)))),
                self.every(t,self.S,focus(t,self.imp(good,new)))]

    def rows(self,a):
        return self.counter('row',a,[self.s],self.M,self.one,lambda x,v:self.bit(self.rel(self.s,x),v))

    def claim(self,part):
        a,b,rest=self.unpair(part,3)
        row=self.rows(a)
        counts=self.digits(b)
        x,y=self.variables(4760,2)
        def read(x,k,f):return self.every(x,self.B,self.imp(counts(self.L,x,k),f))
        pay=self.le(self.mul(self.K,x),self.add(self.mul(self.K,y),self.double(self.L)))
        goal=read(x,self.old,read(y,self.new,pay))
        assert rest==self.close([],[*self.requirements(),*self.links(row)],goal),'array mismatch'


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Digit().check(sys.argv[1])
