"""Recognize the implication from an incidence count to a parent test."""
from audit_occupied_cells import Audit as Previous
from audit_digit import Digit
import sys


class ParentMap:
    def mapped_cell(self):return self.cell
    def map_base(self):return self.address

    def image(self,k,h):return self.rel(self.add(self.map_base(),k),h)

    def injective(self):
        k,v,h=self.variables(7858,3)
        single=self.close([],[self.image(k,h),self.image(v,h)],self.eq(k,v))
        return self.every(k,self.M,self.every(v,self.M,self.every(h,self.mapped_cell().N,single)))

    def cover(self,y,b,t,s):
        k,h=self.variables(7856,2)
        member=self.mapped_cell().members(y,b,t).member(h)
        hit=self.both(self.image(k,h),member)
        return self.every(k,self.M,self.imp(self.edge(s,k),self.some(h,self.mapped_cell().N,hit)))


class Audit(ParentMap,Previous):
    def __init__(self):
        super().__init__()
        self.M=self.l

    def inputs(self):return [self.le(self.M,self.limit)]

    def claim(self,part):
        f=self.cell
        first,rows,other=self.unpair(part,3)
        f.read_count(first)
        s,=self.variables(7866,1)
        def weight(i,v):return self.bit(self.edge(s,i),v)
        graph=self.counter('parent incidence row',rows,[s],self.M,self.one,weight,extra=[self.M])
        y,b,t=self.y,self.b,self.t
        d,a=self.variables(7862,2)
        goal=self.all(d,self.imp(Digit.test(self,a,d),f.passes(y,b,t,d)))
        enough=self.every(a,self.B,self.imp(graph(self.M,a,s),goal))
        hs=[self.le(self.K,self.H),self.le(self.d,self.H),*self.division(),
            f.palette.defined(),f.palette.separation(),self.lt(self.one,t),
            self.cover(y,b,t,s),self.injective()]
        assert other==self.close([s],hs,enough)
        print('Parent digit from a row of representatives with disjoint images confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
