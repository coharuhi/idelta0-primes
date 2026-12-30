"""Recognize the two directions of the matching of child representatives."""
from audit_parent_row import ParentMap
from audit_occupied_cells import RankedCell
from audit_packing import Statement
from audit_digit import Digit
import sys


class ChildMap(ParentMap):
    def functional(self):
        k,h,v=self.variables(7869,3)
        n=self.mapped_cell().N
        same=self.close([],[self.image(k,h),self.image(k,v)],self.eq(h,v))
        return self.every(k,self.M,self.every(h,n,self.every(v,n,same)))

    def correspondence(self,y,b,t,s):
        f=self.mapped_cell()
        slots=f.members(y,b,t)
        h,a,i,k=self.variables(7872,4)
        match=self.some(h,f.N,self.both(slots.rep(a,i,h),self.image(k,h)))
        edge=self.both(self.edge(s,k),match)
        forward=self.every(i,a,self.some(k,self.M,edge))
        back=self.every(k,self.M,self.imp(self.edge(s,k),self.some(i,a,edge)))
        return self.every(a,slots.limit,self.imp(slots.best(a),self.both(forward,back)))


class Audit(ChildMap,Statement):
    def __init__(self):
        super().__init__()
        self.K,self.A,self.base=self.variables(7698,3)
        self.y,self.b,self.t=self.variables(7835,3)
        self.M,self.address=self.variables(7769,2)
        self.cell=RankedCell(self,self.K,self.A,self.base)

    def parameters(self):
        return [self.K,self.A,self.base,*self.cell.args,self.y,self.b,self.t,self.M,self.address]

    def inputs(self):return [self.le(self.M,self.limit),self.le(self.K,self.limit)]

    def claim(self,part):
        f=self.cell
        first,rows,other=self.unpair(part,3)
        f.read_count(first)
        s,=self.variables(7866,1)
        def weight(i,v):return self.bit(self.edge(s,i),v)
        graph=self.counter('child incidence row',rows,[s],self.M,self.one,weight,extra=[self.M])
        y,b,t=self.y,self.b,self.t
        d,v=self.variables(7886,2)
        rule=self.all(d,self.imp(f.passes(y,b,t,d),Digit.test(self,v,d)))
        enough=self.every(v,self.B,self.imp(graph(self.M,v,s),self.both(self.le(v,self.K),rule)))
        hs=[self.lt(self.zero,t),self.functional(),self.injective(),self.correspondence(y,b,t,s)]
        assert other==self.close([s],hs,enough)
        print('Cap and child comparison from a matching of canonical representatives confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
