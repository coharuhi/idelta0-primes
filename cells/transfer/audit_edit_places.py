"""Recognize the divisor test and exponent bound at each reader slot."""
from audit_place_bounds import Audit as Previous,Syntax
from audit_xor_shift import Binary
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        m,L,x,j=a.variables(2950,4)
        args=[self.place(m,L),a.le(x,L),Binary(a).dy(x)]
        found=a.some(j,a.inc(m),a.both(a.lt(j,x),self.place(j,x)))
        return a.close([m,L,x],args,found)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('Every valid slot is a binary place with an exponent at most the specified maximum.')
