"""Reconstruct the maximum, canonical representatives and digit test."""
from audit import Syntax
import sys


class Slots:
    def __init__(self,a,K,U,N):
        self.a,self.K,self.U,self.N=a,K,U,N
        self.limit=a.inc(K)

    def member(self,h):
        a=self.a
        return a.rel(a.mul(self.U,self.K),h)

    def slot(self,s,i,h):
        a=self.a
        j,=a.variables(7710,1)
        def marked(v):return a.rel(a.add(a.mul(s,self.K),v),h)
        return a.conj(self.member(h),marked(i),-a.some(j,i,marked(j)))

    def fills(self,l,s):
        a=self.a
        i,h=a.variables(7686,2)
        return a.every(i,l,a.some(h,self.N,self.slot(s,i,h)))

    def reaches(self,l):
        a=self.a
        s,=a.variables(7713,1)
        return a.some(s,self.U,self.fills(l,s))

    def best(self,l):
        a=self.a
        b,=a.variables(7714,1)
        upper=a.every(b,self.limit,a.imp(self.reaches(b),a.le(b,l)))
        return a.both(self.reaches(l),upper)

    def eligible(self,l,i,h):
        a=self.a
        s,=a.variables(7715,1)
        v,=a.variables(7713,1)
        seed=a.both(self.fills(l,s),-a.some(v,s,self.fills(l,v)))
        return a.some(s,self.U,a.both(seed,self.slot(s,i,h)))

    def rep(self,l,i,h):
        a=self.a
        v,=a.variables(7716,1)
        return a.both(self.eligible(l,i,h),-a.some(v,h,self.eligible(l,i,v)))

    def selection(self):
        a,N=self.a,self.N
        l,b,i,j,h,k=a.variables(7726,6)
        v,=a.variables(7722,1)
        total=a.some(v,N,self.rep(l,i,v))
        one=a.every(k,N,a.imp(self.rep(l,i,k),a.eq(h,k)))
        distinct=a.every(j,l,a.imp(self.rep(l,j,h),a.eq(i,j)))
        props=a.every(h,N,a.imp(self.rep(l,i,h),a.conj(self.member(h),one,distinct)))
        unique=a.every(b,self.limit,a.imp(self.best(b),a.eq(l,b)))
        choices=a.every(i,l,a.both(total,props))
        return a.every(l,self.limit,a.imp(self.best(l),a.both(unique,choices)))

    def passes(self,d):
        a,K=self.a,self.K
        r,l,s=a.variables(7683,3)
        data=a.conj(a.le(a.sq(r),d),a.le(K,a.add(l,r)),self.fills(l,s))
        return a.some(r,K,a.some(l,self.limit,a.some(s,self.U,data)))

    def digits(self):
        a,K=self.a,self.K
        l,d=a.variables(7735,2)
        r,=a.variables(4700,1)
        test=a.some(r,K,a.both(a.le(a.sq(r),d),a.le(K,a.add(l,r))))
        hit=self.passes(d)
        both=a.both(a.imp(hit,test),a.imp(test,hit))
        return a.every(l,self.limit,a.imp(self.best(l),a.all(d,both)))

    def result(self):
        a=self.a
        l,=a.variables(7717,1)
        return a.conj(a.some(l,self.limit,self.best(l)),self.selection(),self.digits())


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    K,U,N=a.variables(7740,3)
    t=Slots(a,K,U,N)
    assert target==a.close([K,U,N],[a.lt(a.zero,U)],t.result())
    print('Maximum, least seed and hole, functionality, distinctness and both digit implications confirmed.')
