"""Audit the block order, bit widths, marker space and exact conclusion."""
from audit_edit_places import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def statement(self):
        a=self.a
        c,v,d,U=a.variables(3011,4)
        j,i=a.variables(3002,2)
        x=self.V(3008)
        args=[a.lt(a.zero,v),self.place(d,U),a.lt(a.mul(v,c),d)]
        bit=self.bit(U,x,a.add(a.mul(v,j),i))
        rows=a.every(j,c,a.every(i,v,self.iff(bit,a.rel(j,i))))
        return a.close([c,v,d,U],args,a.some(x,U,a.both(a.lt(a.zero,x),rows)))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==Audit(a).statement()
    print('A single positive code contains every bit in the free rectangle.')
