"""Audit the fixed quadratic row, the operational seed shift and both tests."""
from audit_indexed import Audit as Previous
from audit_seed_action import Seed
import sys


class Audit(Previous):
    def records(self):
        s=Seed(self)
        k,x=s.V(6814),s.V(7300)
        raw=[s.grid_test(s.f,x,flip) for flip in (False,True)]
        def order(e):
            left=self.imp(self.rel(k,x),raw[e])
            right=self.imp(raw[1-e],self.rel(self.add(k,self.P),x))
            return self.every(x,self.limit,self.both(left,right))
        facts=self.both(s.in_range,self.either(order(0),order(1)))
        bindings=[(s.seed,self.codes),*[(q,s.radix) for q in s.row],(s.f,s.tests)]
        for t,bound in reversed(bindings):facts=self.some(t,bound,facts)
        return self.every(k,self.codes,self.imp(self.rel(s.V(6811),k),facts))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
