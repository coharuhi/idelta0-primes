"""Audit the minimum, flat bit order, prediction, and row transport rule."""
from audit_edit_places import Audit as Previous,Syntax
from audit_canonical_edit import canonical
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        h,v,U=args=a.variables(3832,3)
        z,w,i,u,x=a.variables(3827,5)
        t=self.V(3800)
        r=self.V(3825)
        length=a.mul(v,a.inc(h))
        def cell(z):return self.bit(U,z,a.add(a.mul(length,i),t))
        def same(f,g):return a.every(t,length,self.iff(f,g))
        def row(z,u):return same(cell(z),self.bit(U,u,t))
        def least(u):return canonical(a,self,U,h,v,u)
        def beta(z):return a.some(r,U,a.conj(row(z,r),least(r),a.rel(r,x)))
        hs=[a.lt(u,U),row(z,u),least(u)]
        test=a.close([z,i,u,x],hs,self.iff(beta(z),a.rel(u,x)))
        move=a.close([z,w,i,x],[same(cell(z),cell(w)),beta(z)],beta(w))
        return a.close(args,[a.lt(a.zero,v)],a.both(test,move))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('Least positive representative, signal and agreement on a saved row confirmed.')
