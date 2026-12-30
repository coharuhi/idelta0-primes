"""Read the endpoint lemma directly as dyadic intervals."""
from audit_xor_shift import Binary
from audit import Syntax
import sys


class Kept:
    def __init__(self,a,Q,base):
        self.a,self.Q,self.base=a,Q,base

    def inside(self,x,t,c):
        a=self.a
        return a.both(a.le(a.mul(t,c),x),a.lt(x,a.mul(t,a.inc(c))))

    def kept(self,y,h,limit):
        a=self.a
        t,c=a.variables(7650,2)
        bit=a.rel(a.add(self.base,a.add(a.mul(y,self.Q),t)),c)
        side=a.both(a.imp(bit,self.inside(h,t,a.inc(a.double(c)))),
                    a.imp(-bit,self.inside(h,t,a.double(c))))
        rule=a.imp(self.inside(h,a.double(t),c),side)
        return a.every(t,limit,a.imp(Binary(a).dy(t),a.every(c,a.inc(h),rule)))

    def statement(self):
        a,Q=self.a,self.Q
        w,x,y,c=a.variables(7652,4)
        hs=[Binary(a).dy(Q),self.kept(w,x,Q),self.kept(w,y,Q),
            self.inside(x,Q,c),self.inside(y,Q,c)]
        return a.close([Q,self.base,w,x,y,c],hs,a.eq(x,y))


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    a=Syntax()
    target=a.read(sys.argv[1])
    assert target==Kept(a,*a.variables(7661,2)).statement()
    print('An arbitrary choice of halves leaves at most one survivor in every Q-block.')
