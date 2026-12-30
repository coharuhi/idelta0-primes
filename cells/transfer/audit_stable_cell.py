"""Recognize the earlier-survival equivalence and the transported test."""
from audit_branches import Audit as Previous
import sys


def agrees(a,cell,x,y,t):
    h,=a.variables(8095,1)
    left=cell.select.kept(x,h,t)
    right=cell.select.kept(y,h,t)
    return a.every(h,cell.N,a.both(a.imp(left,right),a.imp(right,left)))


class Audit(Previous):
    def claim(self,part):
        first,rest=self.pair(part)
        f=self.cell
        f.read_count(first)
        x,y,b,t=self.variables(8112,4)
        d,=self.variables(8111,1)
        hs=[agrees(self,f,x,y,t),f.passes(y,b,t,d)]
        assert rest==self.close([x,y,b,t,d],hs,f.passes(x,b,t,d))
        print('Agreement of earlier survivors suffices to transport the digit test.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
