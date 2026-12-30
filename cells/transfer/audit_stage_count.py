"""Verify the block width and the exact costs of all stages."""
from audit_sixth import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def stage_facts(self,n,H,r,w,pitch,J,Q):
        a=self.a
        four=lambda x:a.double(a.double(x))
        cost=four(four(a.inc(a.add(a.double(J),J))))
        return [self.place(a.mul(J,r),Q),a.lt(a.one,Q),a.le(four(n),Q),a.lt(cost,H),
                a.le(a.add(a.mul(J,pitch),w),H),
                a.le(a.mul(a.double(a.inc(J)),a.inc(w)),a.sq(a.sq(H)))]

    def statement(self):
        a=self.a
        J,Q=a.variables(2845,2)
        args=a.variables(2849,8)
        n,m,t,H,X,r,w,pitch=args
        hs=[self.place(m,t),a.lt(a.inc(n),a.double(t)),self.place(H,X),
            a.le(a.mul(self.num(64),a.add(m,self.num(3))),H),a.le(self.num(64),r),
            a.eq(w,a.mul(self.num(6),r)),a.eq(pitch,a.mul(self.num(5),r)),a.le(a.mul(self.num(64),w),H)]
        found=a.conj(*self.stage_facts(n,H,r,w,pitch,J,Q))
        return a.close(args,hs,a.some(J,a.inc(H),a.some(Q,a.inc(X),found)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('The block width covers the input and the stage and window budgets hold.')
