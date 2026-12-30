"""Audit the low digit of a word placed by a full-width mask."""
from audit_placement import Ordered, Syntax, Binary
import sys


class Digit(Ordered):
    def __init__(self,a):
        super().__init__(a,False)
        self.q=self.V(7525)

    def top_digit(self):
        return self.a.change(self.hypotheses[0],{self.X:self.q,self.H:self.layout.r})

    def digit(self,j,y,d):
        a=self.a
        t=self.V(7512)
        same=self.iff(self.bit(self.X,y,self.at(j,t)),self.bit(self.q,d,t))
        return a.every(t,self.layout.r,same)

    def statement(self):
        a=self.a
        j,x,m,b,d,y=a.variables(7515,6)
        pair=Binary(a).xor(self.q,m,b,d)
        rule=a.imp(self.placed(j,b,x,y),self.digit(j,y,d))
        trials=a.every(b,self.q,a.every(d,self.q,a.imp(pair,a.every(y,self.X,rule))))
        low_fits=a.le(self.at(j,self.layout.r),self.H)
        body=a.close([j,x],[low_fits],a.some(m,self.q,trials))
        args=[self.H,self.X,self.n,self.q,self.layout.r,self.pitch,self.w]
        return a.close(args,[self.top_digit(),a.le(self.q,self.n),*self.layout.shape()],body)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Digit(a).statement(),'wrong low digit or shift range'
    print('Last digit uses q masks and a single shift before all trials.')
