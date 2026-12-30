"""An admissible block exists and its number is unique."""
from audit_place_products import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def __init__(self,a):
        super().__init__(a)
        self.J=self.V(4902)
        self.Q=self.V(7664)
        self.r=self.layout.r

    def scale(self,k,t):return self.place(self.a.mul(k,self.r),t)

    def block(self,j,y,b):
        a=self.a
        u,i=a.variables(7701,2)
        low=self.bit(self.Q,b,a.add(a.mul(i,self.r),u))
        high=self.bit(self.X,y,self.at(a.inc(a.add(j,i)),u))
        match=a.every(u,self.r,self.iff(low,high))
        return a.every(i,self.J,a.imp(a.lt(a.add(j,i),self.J),match))

    def result(self,j,y,t):
        a,Q=self.a,self.Q
        b,c=a.variables(7964,2)
        def conditions(v):return [a.lt(a.mul(v,t),Q),self.block(j,y,v)]
        rule=a.every(c,Q,a.close([],conditions(c),a.eq(b,c)))
        return a.some(b,Q,a.conj(*conditions(b),rule))

    def statement(self):
        a=self.a
        j,y,m,t,U=a.variables(7970,5)
        hs=[a.eq(a.add(j,m),self.J),self.scale(j,t),self.scale(m,U),a.eq(self.Q,a.mul(t,U))]
        claim=a.close([j,y,m,t,U],hs,self.result(j,y,t))
        return a.close([self.X,self.J,self.Q,self.pitch,self.r],[self.scale(self.J,self.Q)],claim)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Existence and uniqueness of the block specified by the higher digits confirmed.')
