"""Reconstruct the digit and pair intervals in both orders."""
from audit import Syntax
import sys


class Layout:
    def __init__(self,a):
        self.a=a
        self.r=a.variables(7470,1)[0]
        self.pitch=a.variables(7430,1)[0]
        self.w=a.variables(4903,1)[0]

    def shape(self):
        a=self.a
        return [a.eq(a.add(self.pitch,self.r),self.w),a.le(self.r,self.pitch)]

    def position(self,post,x,y):
        a,r,p,w=self.a,self.r,self.pitch,self.w
        def segment(i,j,k,l):
            return a.conj(a.le(i,x),a.lt(x,j),a.le(k,y),a.lt(y,l),
                          a.eq(a.add(x,k),a.add(y,i)))
        units=(a.zero,r)
        tens=(r,a.double(r))
        first=segment(a.zero,r,*(tens if post else units))
        field=segment(r,p,a.double(r),w)
        last=segment(p,w,*(units if post else tens))
        return a.either(first,a.either(field,last))

    def laws(self,post):
        a=self.a
        x,y,z=a.variables(7471,3)
        f=lambda t,b:self.position(post,t,b)
        def all_some(p):return a.every(x,self.w,a.some(y,self.w,p))
        def unique(p,q):return a.close([x,y,z],[p,q],a.eq(y,z))
        return a.conj(all_some(f(x,y)),unique(f(x,y),f(x,z)),
                      all_some(f(y,x)),unique(f(y,x),f(z,x)))

    def statement(self):
        a=self.a
        body=a.both(self.laws(False),self.laws(True))
        return a.close([self.r,self.pitch,self.w],self.shape(),body)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Layout(a).statement(),'wrong position maps'
    print('Both orders of the three blocks are bijections.')
