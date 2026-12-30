"""Both short addresses and the long one recover exactly one signed query."""
from audit_edit_address import Syntax
import sys


class QueryCell:
    def __init__(self,a,o,r,U,T,p):
        self.a,self.o,self.r,self.U,self.T,self.p=a,o,r,U,T,p
        self.P=a.sq(p)

    def args(self,k):return [self.U,self.p,self.P] if k==2 else [self.T,self.U,self.P]

    def offset(self,k,x,y):
        a=self.a
        if k==2:
            index=a.add(a.double(a.mul(self.T,self.U)),a.add(a.mul(x,self.p),y))
        else:
            index=a.double(a.add(a.mul(x,self.U),y))
            if k:index=a.inc(index)
        return a.add(self.o,a.mul(self.r,index))

    def index(self,t,post):return self.a.add(self.P,t) if post else t

    def close(self,k,args,op,body):
        for x,n in reversed(list(zip(args,self.args(k)))):body=op(x,n,body)
        return body

    def read(self,o,pos,fn):
        a=self.a
        x,y,t=args=a.variables(3204,3)
        def entry(k,post):
            hs=[a.eq(o,self.offset(k,x,y)),a.eq(pos,self.index(t,post)),fn(k,x,y,t,post)]
            return self.close(k,args,a.some,a.conj(*hs))
        return a.fold(a.either,[entry(k,b) for k in range(3) for b in (False,True)][:-1],entry(2,True))

    def statement(self):
        a=self.a
        x,y,t=args=a.variables(3210,3)
        def test(k,x,y,t,b):
            code=[a.zero,a.one,a.double(a.one)][k]
            return a.rel(a.add(code,a.mul(x,y)),a.inc(t) if b else t)
        def case(k,b):
            hit=self.read(self.offset(k,x,y),self.index(t,b),test)
            cell=test(k,x,y,t,b)
            return a.both(a.imp(hit,cell),a.imp(cell,hit))
        def side(k):return self.close(k,args,a.every,a.both(case(k,False),case(k,True)))
        return a.conj(*map(side,range(3)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    o,r,U,T,p=args=a.variables(3213,5)
    gs=[a.lt(a.zero,n) for n in (r,U,p)]
    assert a.read(sys.argv[1])==a.close(args,gs,QueryCell(a,*args).statement())
    print('All six address types decode to precisely their own test.')
