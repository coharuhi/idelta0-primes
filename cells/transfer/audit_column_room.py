"""Verify the widths of columns, coefficient vectors and evaluated rows."""
from audit_sixth import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        h,H,U,w=a.variables(8183,4)
        match=a.eq(a.sq(a.mul(a.sq(U),U)),H)
        paid=a.le(a.sq(a.sq(a.mul(self.num(8),w))),U)
        hs=[a.lt(a.zero,h),match,paid,a.eq(a.mul(self.num(12),h),w)]
        c=self.V(8180)
        v=a.double(a.double(h))
        n=a.mul(self.num(8),H)
        d=a.mul(self.num(16),H)
        size=a.mul(c,v)
        count=a.some(c,a.inc(a.inc(n)),a.conj(a.lt(a.zero,c),a.le(n,size),a.lt(size,d)))
        slots=h
        for _ in range(5):slots=a.inc(slots)
        limits=[a.lt(a.zero,v),a.le(v,H),a.le(a.mul(v,slots),H),a.le(a.mul(v,a.inc(a.sq(U))),H)]
        return a.close([h,H,U,w],hs,a.conj(*limits,count))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('The field width covers a long word and leaves room for the evaluated coefficients.')
