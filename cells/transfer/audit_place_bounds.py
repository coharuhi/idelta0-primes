"""Recognize elementary place arithmetic from the published log graph."""
from audit_place_products import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def rounded(self,x):
        a=self.a
        i,t=a.variables(2804,2)
        hit=a.both(self.place(i,t),a.lt(x,a.double(t)))
        return a.some(i,x,a.some(t,a.inc(x),hit))

    def statement(self):
        a=self.a
        unit=self.place(a.zero,a.one)
        i,u=a.variables(2790,2)
        step=a.close([i,u],[self.place(i,u)],self.place(a.inc(i),a.double(u)))
        i,u,j=a.variables(2797,3)
        v,=a.variables(2803,1)
        result=self.place(a.add(i,j),a.mul(u,v))
        high=a.close([j,v],[self.place(j,v)],result)
        product=a.close([i,u],[self.place(i,u)],high)
        x,=a.variables(2813,1)
        low=a.close([x],[a.lt(a.zero,x)],self.rounded(x))
        return a.conj(unit,step,product,low)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Unit, doubling, products and rounding down to a binary place confirmed.')
