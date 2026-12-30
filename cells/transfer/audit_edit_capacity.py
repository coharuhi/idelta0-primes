"""Verify the actual two reader bounds and both candidate formulas."""
from audit_edit_code import Audit as Code,Binary
from audit_reader_sizes import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        h,H,X,U,w=a.variables(2987,5)
        T=self.sizes(H,U,w)[2]
        brief=a.add(a.inc(a.double(w)),T)
        d=a.mul(self.num(16),H)
        codes=self.origins(X)[2]
        hs=[a.lt(a.zero,h),self.place(h,H),self.place(H,X),
            a.eq(a.sq(a.mul(a.sq(U),U)),H),a.le(a.sq(a.sq(a.mul(self.num(8),w))),U),
            a.le(a.mul(self.num(64),w),H),a.eq(a.mul(self.num(12),h),w)]
        t=Code(a)
        def candidate(length,b):
            h,i,x=a.variables(2969,3)
            p=self.V(2942)
            bit=t.bit(codes,x,a.add(a.mul(b,p),i))
            read=a.some(p,a.inc(h),a.both(t.place(p,h),bit))
            match=t.iff(read,a.rel(h,i))
            slots=a.every(h,a.inc(length),a.imp(Binary(a).dy(h),a.every(i,b,match)))
            return a.some(x,codes,a.both(a.lt(a.zero,x),slots))
        return a.close([h,H,X,U,w],hs,a.both(candidate(d,self.num(8)),candidate(H,brief)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('Positive candidates below X^16 for a long column and the entire short reader confirmed.')
