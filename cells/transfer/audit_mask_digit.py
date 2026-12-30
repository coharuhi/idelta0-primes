"""Recognize the two low-digit laws and existence for the first order."""
from audit_last_digit import Digit,Ordered,Syntax
import sys


class Audit(Digit):
    def statement(self):
        a=self.a
        other=Ordered(a,True)
        j,x,y,g,d=a.variables(7893,5)
        def read(w):
            index=a.add(a.mul(g,self.q),d)
            digits=self.digit(a.inc(j) if w.post else j,y,d)
            return a.close([j,x,y,g,d],[w.ordered(j,index,x,y)],digits)
        first,last=read(self),read(other)
        j,b,x,y=a.variables(7898,4)
        fits=a.le(self.at(j,self.w),self.H)
        exists=a.close([j,b,x],[fits],a.some(y,self.X,self.ordered(j,b,x,y)))
        args=[self.H,self.X,self.n,self.q,self.layout.r,self.pitch,self.w]
        hs=[self.hypotheses[0],self.top_digit(),a.le(self.q,self.n),*self.layout.shape()]
        return a.close(args,hs,a.conj(first,last,exists))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Both tested digits and direct insertion of a numerical mask confirmed.')
