"""Reconstruct the combined contradiction with arithmetic public long keys."""
from audit_unshift import Audit as Previous
from audit_ledger import SliceSpec
import sys


class Audit(Previous):
    def __init__(self):
        super().__init__()
        self.sample=SliceSpec(self)
        s=self.sample
        assert s.p==self.p and s.domain==self.limit and s.P==self.P
        assert s.offset(self.one,self.one)==self.long_offset(self.one,self.one)

    def rel(self,x,y):
        # The old long marker 6003 has been replaced by h < M everywhere.
        # The operational marker is still 6811.
        if x==self.mk('v',6003):return self.lt(y,self.sample.cap)
        return super().rel(x,y)

    def parameters(self):
        names=super().parameters()
        names.remove(self.long_mark)
        return names+list(self.sample.params)

    def inputs(self):
        s=self.sample
        return [*super().inputs(),*s.hypotheses,self.le(s.cap,self.codes),
                self.le(self.mul(self.big.unit,s.cap),self.big.N)]

    def banks(self):
        h,y=self.variables(7131,2)
        laws=self.both(*self.witnesses(self.long_offset(h,y)))
        return self.every(h,self.sample.cap,self.every(y,self.p,laws))

    def records(self):
        s=self.sample
        g,k,a=s.g,s.V(6814),s.V(6841)
        n=self.limit
        z=s.V(6842)
        r=s.V(4600)
        def inject(tag,src,dst):
            labels=self.labels(tag,n,n,lambda i:self.rel(src,i))
            used=self.some(r,n,self.rel(self.add(tag,r),z))
            legal=self.every(z,n,self.imp(used,self.rel(dst,z)))
            return labels,legal
        facts=self.conj(*inject(a,k,g),*inject(self.add(a,n),self.add(g,self.P),self.add(k,self.P)),
                        s.in_range,s.comparison())
        bindings=[(g,self.codes),(a,self.codes),(s.seed,self.codes),
                  *[(q,s.radix) for q in s.row],(s.f,s.tests)]
        for t,b in reversed(bindings):facts=self.some(t,b,facts)
        return self.every(k,self.codes,self.imp(self.rel(s.V(6811),k),facts))

    def premises(self,row):
        # Keep the short assignment. The new long premises are checked last.
        return super().premises(row)[:-1]

    def word_inputs(self,score):
        sep,room,aligned,*other=super().word_inputs(score)
        return [sep,aligned,*other,self.sample.public(),self.banks(),self.records()]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
