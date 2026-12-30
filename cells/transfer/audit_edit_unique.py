"""Recognize the same least edit as in the two guarded readers."""
from audit_whole import Reader
from audit import Syntax
import sys


class Raw(Reader):
    def __init__(self,a,N,L):
        self.a,self.N,self.L=a,N,L
        self.top=a.inc(L)

    def raw(self,z,w):return self.a.rel(z,w)

    def bindings(self,c,h,x):return [(c,self.N),(h,self.top),(x,self.N)]


def statement(a):
    N,L=a.variables(8136,2)
    s=Raw(a,N,L)
    c,h,x,d,k,y=a.variables(8130,6)
    args=s.bindings(c,h,x)+s.bindings(d,k,y)
    value=a.conj(a.eq(c,d),a.eq(h,k),a.eq(x,y))
    body=a.close([],[s.picked(c,h,x),s.picked(d,k,y)],value)
    for v,n in reversed(args):body=a.every(v,n,body)
    return a.close([N,L],[],body)


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    assert a.read(sys.argv[1])==statement(a)
    print('The first missed state, slot and requested word are unique.')
