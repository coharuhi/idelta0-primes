"""Recognize both short orders, the unique stage and long boundary."""
from audit import Syntax
import sys


class Address:
    def __init__(self,a,o,r,U,T):
        self.a,self.o,self.r,self.U,self.T=a,o,r,U,T

    def start(self,i):
        a=self.a
        return a.add(self.o,a.mul(self.r,a.double(a.mul(i,self.U))))

    def inside(self,z,i):
        a=self.a
        return a.both(a.le(self.start(i),z),a.lt(z,self.start(a.inc(i))))

    def statement(self):
        a=self.a
        i,j,g,z,k,p,y=a.variables(8166,7)
        boundary=self.start(self.T)
        def side(second):
            v=a.double(a.add(a.mul(i,self.U),g))
            off=a.add(self.o,a.mul(self.r,a.inc(v) if second else v))
            return a.both(self.inside(off,i),a.lt(off,boundary))
        both=a.every(i,self.T,a.every(g,self.U,a.both(side(False),side(True))))
        unique=a.close([z,i,j],[self.inside(z,i),self.inside(z,j)],a.eq(i,j))
        loc=a.add(a.double(a.mul(self.T,self.U)),a.add(a.mul(k,p),y))
        later=a.close([k,p,y],[],a.le(boundary,a.add(self.o,a.mul(self.r,loc))))
        args=[self.o,self.r,self.U,self.T]
        hs=[a.lt(a.zero,self.r),a.lt(a.zero,self.U)]
        return a.close(args,hs,a.conj(both,unique,later))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Address(a,*a.variables(8173,4)).statement()
    print('Both short addresses identify their stage and precede the long addresses.')
