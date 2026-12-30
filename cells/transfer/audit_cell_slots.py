"""Specialize the bounded representatives to the published cell grammar."""
from audit_cell_edges import Cell
from audit_slots import Slots,Syntax
import sys


class CellSlots(Slots):
    def __init__(self,f,y,b,t,U):
        self.f,self.y,self.b,self.t=f,y,b,t
        super().__init__(f.a,f.K,U,f.N)

    def member(self,h):
        a,y,b,t,f=self.a,self.y,self.b,self.t,self.f
        k,=a.variables(7681,1)
        size=a.mul(f.K,t)
        block=a.some(k,size,f.pad.reaches(a.add(a.mul(size,b),k),h))
        return a.both(f.select.kept(y,h,t),block)

    def slot(self,s,i,h):return self.f.slot(self.y,self.b,self.t,s,i,h)

    def passes(self,d):
        test=self.f.passes(self.y,self.b,self.t,d)
        assert super().passes(d)==test
        return test


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    a.X,=a.variables(1900,1)
    K,A,base=a.variables(7698,3)
    f=Cell(a,K,A,base)
    y,b,t=a.variables(7743,3)
    slots=CellSlots(f,y,b,t,a.inc(a.sq(a.sq(a.X))))
    args=[a.X,K,A,base,*f.args,y,b,t]
    assert target==a.close(args,[a.lt(a.zero,t)],slots.result())
    print('Canonical distinct representatives of the padded cell at every positive scale confirmed.')
