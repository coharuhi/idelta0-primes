"""Check both implications for the same arithmetic mask in every record."""
from audit_indexed import Audit as Previous
from audit_xor_shift import Binary
import sys


class Audit(Previous):
    def records(self):
        s=self.sample
        g,k,a=s.g,s.V(6814),s.V(6841)
        n=self.limit
        b=Binary(self)
        facts=self.conj(b.points(n,a,k,g),b.points(n,a,self.add(g,self.P),self.add(k,self.P)),
                        s.in_range,s.comparison())
        bindings=[(g,self.codes),(a,n),(s.seed,self.codes),
                  *[(q,s.radix) for q in s.row],(s.f,s.tests)]
        for t,bound in reversed(bindings):facts=self.some(t,bound,facts)
        return self.every(k,self.codes,self.imp(self.rel(s.V(6811),k),facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
