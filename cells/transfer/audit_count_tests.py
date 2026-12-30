"""Reconstruct the digit indicators directly from the incidence graph."""
from audit_digit import Digit
import sys


class Direct:
    def decision(self,row,post,i):
        b,t,d,a=self.variables(7840,4)
        q=self.q
        s=t if post else self.add(self.S,t)
        k=t if post else self.add(self.mul(b,q),t)
        pos=self.eq(i,self.add(self.mul(k,q),d))
        ok=self.conj(pos,row(self.M,a,s),self.test(a,d))
        value=self.some(t,self.S if post else q,self.some(d,q,self.some(a,self.B,ok)))
        return value if post else self.some(b,self.P,value)


class Audit(Direct,Digit):
    def claim(self,part):
        a,b,c,rest=self.unpair(part,4)
        row=self.rows(a)
        def read(block,k,x):
            def weight(i,v):return self.bit(self.decision(row,k,i),v)
            col=self.counter('arithmetic digit test',block,[],self.L,self.one,weight)
            return col(self.L,x)
        x,y=self.variables(4760,2)
        pay=self.le(self.mul(self.K,x),self.add(self.mul(self.K,y),self.double(self.L)))
        end=self.every(y,self.B,self.imp(read(c,True,y),pay))
        goal=self.every(x,self.B,self.imp(read(b,False,x),end))
        assert rest==self.close([],self.requirements(),goal),'array mismatch'


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
