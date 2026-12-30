"""Identify the precise parent and child in the two ordered windows."""
from audit_index_word import Audit as Previous,Syntax
from audit_placement import Ordered
import sys


class Audit(Previous):
    def __init__(self,a):
        super().__init__(a)
        self.other=Ordered(a,True)
        self.q=self.V(7525)

    def parent(self):
        a=self.a
        j,x,y,b,z=a.variables(7990,5)
        hs=[self.other.ordered(j,z,x,y),self.block(a.inc(j),x,b)]
        return a.close([j,x,y,b,z],hs,self.block(a.inc(j),y,b))

    def children(self):
        a=self.a
        j,x,y,b,u,c,d=a.variables(7996,7)
        code=a.add(a.mul(a.add(a.mul(u,self.q),c),self.q),d)
        child=a.add(a.mul(b,self.q),c)
        hs=[a.le(self.q,self.Q),a.lt(c,self.q),a.lt(d,self.q),
            self.ordered(j,code,x,y),self.block(a.inc(j),x,b)]
        return a.close([j,x,y,b,u,c,d],hs,self.block(j,y,child))

    def statement(self):
        a=self.a
        args=[self.H,self.X,self.n,self.q,self.J,self.Q,self.r,self.pitch,self.w]
        hs=[self.place(self.r,self.q),a.le(self.q,self.n),self.top_mask(),*self.layout.shape(),
            self.scale(self.J,self.Q),a.le(self.at(self.J,self.w),self.H)]
        return a.close(args,hs,a.both(self.children(),self.parent()))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('The first order appends the chosen child digit and the second preserves the parent.')
