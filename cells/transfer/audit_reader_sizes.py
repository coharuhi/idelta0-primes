"""Recognize both numeric reader signatures and the public table capacities."""
from audit_error_budget import Audit as Previous,Syntax
from audit_xor_shift import Binary
import sys


class Audit(Previous):
    def readers(self,H,X,w,T,Y):
        a=self.a
        P=a.sq(a.sq(a.sq(H)))
        N=a.sq(a.sq(a.sq(X)))
        M=a.mul(P,a.double(a.mul(a.sq(P),Y)))
        return [N,a.mul(self.num(16),H),a.mul(self.num(8),H),M,H,a.add(a.inc(a.double(w)),T)]

    def origins(self,X):
        a=self.a
        x4=a.sq(a.sq(X))
        return [a.mul(X,x4),a.mul(a.sq(X),x4),a.sq(a.sq(x4))]

    def log_at(self,x,i):
        a=self.a
        hit=-a.nodes[-self.place(i,x)][1]
        return -a.nodes[-hit][2]

    def numeric(self,N,L,b):
        a=self.a
        dy=Binary(a).dy
        return [a.lt(a.one,N),a.lt(a.one,L),dy(L),dy(N),self.log_at(N,b),a.lt(b,L)]

    def statement(self):
        a=self.a
        args=a.variables(2880,7)
        h,H,X,w,T,Y,B=args
        p=a.sq(a.sq(H))
        P=a.sq(p)
        tests=a.sq(P)
        N,L,large,M,small,brief=self.readers(H,X,w,T,Y)
        base,grid,codes=self.origins(X)
        hs=[self.place(h,H),self.place(H,X),a.eq(w,a.mul(self.num(12),h)),self.place(T,Y),
            a.lt(B,X),a.le(self.num(2),H),a.lt(brief,H),a.lt(a.zero,T),a.lt(a.zero,w)]
        cap=a.mul(self.num(2),a.mul(tests,a.mul(H,a.sq(a.sq(X)))))
        size=a.add(base,a.mul(self.num(4),a.mul(tests,a.mul(Y,a.mul(Y,a.inc(T))))))
        extent=a.add(grid,a.double(a.mul(tests,H)))
        facts=[*self.numeric(N,L,large),*self.numeric(M,small,brief),self.place(w,a.mul(p,P)),
               a.le(cap,codes),a.le(a.mul(a.mul(B,X),cap),N),a.le(size,codes),a.le(a.mul(tests,Y),codes),
               a.le(a.mul(P,a.double(a.mul(tests,Y))),M),a.le(a.mul(P,extent),codes)]
        return a.close(args,hs,a.conj(*facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Sizes, dyadicity, exact logarithms and bounds for both readers and all table ranges confirmed.')
