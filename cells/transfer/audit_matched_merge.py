"""Recognize the two membership conditions without any test comparison."""
from audit_counted_merge import Audit as Previous
from audit_child_row import ChildMap
import sys


class Audit(ChildMap,Previous):
    def mapped_cell(self):return self.cells
    def map_base(self):return self.old

    def place_data(self,j,y,t,b):
        w,r=self.windows,self.windows.layout.r
        Q=self.cells.Q
        k,i=self.variables(7701,2)
        here=w.bit(Q,b,self.add(self.mul(i,r),k))
        there=w.bit(self.X,y,w.at(self.inc(self.add(j,i)),k))
        bits=self.every(k,r,w.iff(here,there))
        block=self.every(i,self.J,self.imp(self.lt(self.add(j,i),self.J),bits))
        return [self.scale(j,t),self.lt(self.mul(b,t),Q),block]

    def pre_location(self,j,x):
        u,c,d,y,t,b=self.variables(7907,6)
        Q=self.cells.Q
        g=self.add(self.mul(u,self.q),c)
        ordered=self.windows.ordered(j,self.add(self.mul(g,self.q),d),x,y)
        matches=self.correspondence(y,b,t,self.add(self.S,c))
        body=self.conj(*self.place_data(j,y,t,b),matches)
        cell=self.some(t,self.inc(Q),self.some(b,Q,body))
        words=self.every(y,self.X,self.imp(ordered,cell))
        return self.every(u,self.P,self.every(c,self.q,self.every(d,self.q,words)))

    def post_location(self,j,x):
        s,d,y,t,b=self.variables(7913,5)
        Q=self.cells.Q
        ordered=self.other.ordered(j,self.add(self.mul(s,self.q),d),x,y)
        cover=self.close([],self.place_data(self.inc(j),y,t,b),self.cover(y,b,t,s))
        cell=self.every(t,self.inc(Q),self.every(b,Q,cover))
        return self.every(s,self.S,self.every(d,self.q,self.every(y,self.X,self.imp(ordered,cell))))

    def merge_facts(self,j,x):
        own,freq,_,regular=self.requirements()
        return [own,freq,regular,self.functional(),self.injective(),
                self.pre_location(j,x),self.post_location(j,x)]

    def needs(self,row):
        p=self.cells.palette
        return [p.defined(),p.separation(),*super().needs(row)]


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
