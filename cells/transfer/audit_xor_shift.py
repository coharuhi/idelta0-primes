"""Reconstruct the divisor test, bit relation and count comparison."""
from audit_packing import Statement
import sys


class Binary:
    def __init__(self,a):
        self.a=a

    def dy(self,n):
        a=self.a
        u,v,w=a.variables(240,3)
        even=a.some(w,a.inc(u),a.eq(a.double(w),u))
        cases=a.close([],[a.eq(a.mul(u,v),n),a.lt(a.one,u)],even)
        return a.both(a.lt(a.zero,n),a.every(u,a.inc(n),a.every(v,a.inc(n),cases)))

    def bit(self,x,p):
        a=self.a
        q,=a.variables(7201,1)
        odd=a.inc(a.mul(a.double(a.one),q))
        interval=a.both(a.le(a.mul(p,odd),x),a.lt(x,a.mul(p,a.inc(odd))))
        return a.some(q,a.inc(x),interval)

    def xor(self,n,m,x,y):
        a=self.a
        p,q=a.variables(7203,2)
        def iff(u,v):return a.both(a.imp(u,v),a.imp(v,u))
        same=iff(self.bit(x,p),self.bit(y,p))
        rule=a.imp(a.eq(a.mul(p,q),n),iff(same,-self.bit(m,p)))
        return a.every(p,n,a.every(q,a.inc(n),rule))

    def points(self,n,m,src,dst):
        a=self.a
        x,y=a.variables(7226,2)
        clause=a.close([],[self.xor(n,m,x,y),a.rel(src,x)],a.rel(dst,y))
        return a.every(x,n,a.every(y,n,clause))


class Audit(Statement):
    def parameters(self):return []
    def inputs(self):return []

    def claim(self,part):
        b=Binary(self)
        laws,rest=self.pair(part)
        k,n=self.variables(7237,2)
        m,src,dst=self.variables(7221,3)
        _,u,_,v=self.variables(7228,4)
        counts=self.counter('shifted row',laws,[k],self.limit,self.one,
                            lambda x,t:self.bit(self.rel(k,x),t))
        goal=self.le(u,v)
        for t,r in [(v,dst),(u,src)]:
            goal=self.every(t,self.B,self.imp(counts(n,t,r),goal))
        requires=[self.le(n,self.limit),b.dy(n),b.points(n,m,src,dst)]
        assert rest==self.close([n,m,src,dst],requires,goal),'shift mismatch'


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
