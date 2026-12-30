"""Recognize the unconditional choice of ambient length and binary top."""
from audit_place_bounds import Audit as Previous,Syntax
import sys


class Audit(Previous):
    def num(self,n):
        a=self.a
        if n<2:return (a.zero,a.one)[n]
        if n%2:return a.inc(self.num(n-1))
        return a.double(self.num(n//2))

    def threshold(self):
        a=self.a
        u=a.one
        for _ in range(32):u=a.mul(u,a.double(a.one))
        for _ in range(3):u=a.sq(u)
        return u

    def conditions(self,m,e,H,X):
        a=self.a
        six=a.mul(self.num(6),e)
        room=a.mul(self.num(64),a.add(m,self.num(3)))
        return [a.le(self.num(64),e),self.place(six,H),self.place(H,X),
                a.le(self.threshold(),H),a.le(room,H)]

    def statement(self):
        a=self.a
        n=self.V(2835)
        m,t,e,H,X=a.variables(2825,5)
        size=a.both(self.place(m,t),a.lt(a.inc(n),a.double(t)))
        choices=a.ex(e,a.ex(H,a.ex(X,a.conj(*self.conditions(m,e,H,X)))))
        hit=a.some(t,a.inc(a.inc(n)),a.both(size,choices))
        return a.all(n,a.some(m,a.inc(n),hit))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Audit(a).statement()
    print('Every input has an available ambient top with the required length and divisibility.')
