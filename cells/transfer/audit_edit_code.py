"""Reconstruct the read formula and verify positivity, width and order."""
from audit_edit_places import Audit as Previous,Syntax,Binary
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        m,L,b,d,U=a.variables(2982,5)
        h,i,x=a.variables(2969,3)
        p=self.V(2942)
        args=[self.place(m,L),a.lt(a.zero,b),self.place(d,U),a.lt(a.mul(b,a.inc(m)),d)]
        bit=self.bit(U,x,a.add(a.mul(b,p),i))
        actual=a.some(p,a.inc(h),a.both(self.place(p,h),bit))
        test=self.iff(actual,a.rel(h,i))
        rows=a.every(h,a.inc(L),a.imp(Binary(a).dy(h),a.every(i,b,test)))
        goal=a.some(x,U,a.both(a.lt(a.zero,x),rows))
        return a.close([m,L,b,d,U],args,goal)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('One positive candidate realizes the free bit relation at every dyadic slot.')
