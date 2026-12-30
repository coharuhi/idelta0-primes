"""Audit one masked comparison per long challenge, with no row copy."""
from audit_indexed import Audit as Previous
from audit_xor_shift import Binary
import sys


class Audit(Previous):
    def comparison(self,k,m):
        s=self.sample
        b=Binary(self)
        x,z=self.variables(7300,2)
        direct=[s.special(s.direct(s.f,z,flag)) for flag in (False,True)]
        def one(which):
            left=self.imp(self.rel(k,x),direct[which])
            right=self.imp(direct[1-which],self.rel(self.add(k,self.P),x))
            test=self.imp(b.xor(self.limit,m,x,z),self.both(left,right))
            return self.every(x,self.limit,self.every(z,self.limit,test))
        return self.either(one(0),one(1))

    def records(self):
        s=self.sample
        k,m=s.V(6814),s.V(6841)
        facts=self.both(s.in_range,self.comparison(k,m))
        bindings=[(m,self.limit),(s.seed,self.codes),*[(q,s.radix) for q in s.row],(s.f,s.tests)]
        for t,bound in reversed(bindings):facts=self.some(t,bound,facts)
        return self.every(k,self.codes,self.imp(self.rel(s.V(6811),k),facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
