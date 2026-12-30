"""Recognize injectivity and separation of the two orders of test keys."""
from audit import Syntax
import sys


class Keys:
    def __init__(self,a,L,w):
        self.a,self.L,self.w=a,L,w

    def index(self,j,t,b,post):
        a=self.a
        bank=a.inc(a.double(j)) if post else a.double(j)
        slot=a.add(a.mul(bank,a.inc(self.w)),t)
        return a.add(a.mul(self.L,slot),b)

    def lemma(self):
        a,L,w=self.a,self.L,self.w
        j,t,b,i,v,c=a.variables(2900,6)
        hs=[a.lt(a.zero,L),a.lt(t,a.inc(w)),a.lt(b,L),a.lt(v,a.inc(w)),a.lt(c,L)]
        same=a.conj(a.eq(j,i),a.eq(t,v),a.eq(b,c))
        def compare(p,q):
            equal=a.eq(self.index(j,t,b,p),self.index(i,v,c,q))
            return a.imp(equal,same) if p==q else -equal
        claims=[compare(p,q) for p in (False,True) for q in (False,True)]
        return a.close([L,w,j,t,b,i,v,c],hs,a.conj(*claims))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Keys(a,*a.variables(2906,2)).lemma()
    print('The test number determines the stage, order, prefix and mask.')
