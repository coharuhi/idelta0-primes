"""Recognize the power and width estimates used for parameter selection."""
from audit_ambient import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def window_width(self,e):return self.a.mul(self.num(12),self.a.mul(self.num(6),e))

    def sixth(self,e,H,u):
        a=self.a
        w=self.window_width(e)
        return [self.place(e,u),a.eq(a.sq(a.mul(a.sq(u),u)),H),
                a.le(a.sq(a.sq(a.mul(self.num(8),w))),u),a.le(a.mul(self.num(64),w),H)]

    def statement(self):
        a=self.a
        u=self.V(2840)
        e,H=a.variables(2843,2)
        hs=[a.le(self.num(64),e),self.place(a.mul(self.num(6),e),H)]
        return a.close([e,H],hs,a.some(u,a.inc(H),a.conj(*self.sixth(e,H,u))))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('The sixth root exists and bounds the fourth power of eight window widths.')
