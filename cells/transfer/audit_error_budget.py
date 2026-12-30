"""Recognize the two errors, the isolation threshold and the short length."""
from audit_sixth import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def sizes(self,H,U,w):
        a=self.a
        p=a.sq(a.sq(H))
        N=a.mul(a.sq(H),p)
        T=a.mul(a.sq(U),a.sq(w),w)
        err=a.double(a.mul(N,a.mul(a.sq(U),U)))
        E=a.add(a.double(a.double(a.mul(T,err))),a.double(err))
        return p,N,T,err,E

    def statement(self):
        a=self.a
        H,U,w=a.variables(2864,3)
        p,N,T,err,E=self.sizes(H,U,w)
        P=a.sq(p)
        wide=a.le(a.mul(self.num(64),w),H)
        paid=a.le(a.sq(a.sq(a.mul(self.num(8),w))),U)
        hs=[a.lt(a.zero,w),a.eq(a.sq(a.mul(a.sq(U),U)),H),paid,wide]
        two=a.double(a.one)
        facts=[a.le(a.double(a.mul(w,H,E)),P),a.lt(a.double(a.mul(p,P,H)),a.sq(err)),
               a.le(a.mul(p,a.sq(U)),err),a.le(a.sq(a.inc(a.sq(U))),H),a.le(a.double(T),H),
               a.le(two,p),a.le(H,p),a.lt(a.zero,H),a.lt(a.zero,U),a.lt(a.zero,T),
               a.lt(a.add(a.inc(a.double(w)),T),H),a.le(two,H)]
        return a.close([H,U,w],hs,a.conj(*facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Stage error, short-list error, strict isolation, selector and short-state bounds confirmed.')
