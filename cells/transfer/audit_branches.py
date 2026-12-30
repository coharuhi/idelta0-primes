"""Audit canonical matching and padded containment of the child blocks."""
from audit_occupied_cells import RankedCell
from audit_packing import Statement
import sys


class Branches:
    def __init__(self,a,f,x,b,t):
        self.a,self.f,self.x,self.b,self.t=a,f,x,b,t
        self.K,self.q,self.N=f.K,a.sq(f.K),f.N

    def child(self,c):
        a=self.a
        return self.f.members(self.x,a.add(a.mul(self.b,self.q),c),self.t)

    def active(self,c,i):
        a=self.a
        cell=self.child(c)
        u,=a.variables(8022,1)
        return a.some(u,cell.limit,a.both(cell.best(u),a.lt(i,u)))

    def picked(self,c,i,h):
        a=self.a
        cell=self.child(c)
        u,=a.variables(8022,1)
        return a.some(u,cell.limit,a.conj(cell.best(u),a.lt(i,u),cell.rep(u,i,h)))

    def laws(self):
        a,f=self.a,self.f
        c,d,i,j,h,k=a.variables(8026,6)
        total=a.imp(self.active(c,i),a.some(h,self.N,self.picked(c,i,h)))
        kept,here=a.pair(self.child(c).member(h))
        parent=a.pair(f.members(self.x,self.b,a.mul(self.q,self.t)).member(h))[1]
        unique=a.every(k,self.N,a.imp(self.picked(c,i,k),a.eq(h,k)))
        distinct=a.imp(self.picked(d,j,h),a.both(a.eq(c,d),a.eq(i,j)))
        different=a.every(d,self.q,a.every(j,self.K,distinct))
        data=a.conj(self.active(c,i),kept,here,parent,unique,different)
        rules=a.every(h,self.N,a.imp(self.picked(c,i,h),data))
        return a.every(c,self.q,a.every(i,self.K,a.both(total,rules)))


class Audit(Statement):
    def __init__(self):
        super().__init__()
        self.K,self.A,self.base=self.variables(7698,3)
        self.x,self.b,self.t=self.variables(7835,3)
        self.cell=RankedCell(self,self.K,self.A,self.base)
        self.rows=Branches(self,self.cell,self.x,self.b,self.t)

    def parameters(self):return [self.K,self.A,self.base,*self.cell.args]
    def inputs(self):return []

    def frame(self):
        hs=self.cell.pad.inputs()
        return [self.lt(self.zero,self.K),hs[0],hs[3],self.lt(self.zero,self.t)]

    def claim(self,part):
        first,rest=self.pair(part)
        self.cell.read_count(first)
        assert rest==self.close([self.x,self.b,self.t],self.frame(),self.rows.laws())
        print('Child representatives are distinct and reached by the parent block.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
