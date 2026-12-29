"""Syntax-only audit of isolation among all competitors below X."""
from audit_agreement import Columns
import sys


class Point(Columns):
    def __init__(self):
        super().__init__()
        self.c,=self.variables(6200,1)

    def root(self,v,s):return self.rel(self.add(self.o,self.n,s),v)

    def conditions(self):
        p,n,X=self.p,self.n,self.X
        v,w=self.variables(6208,2)
        add,mul=self.add,self.mul
        space=lambda a:add(self.o,n,p,mul(a,p))
        reps=self.labels(space(v),self.d,p,lambda s:self.root(v,s))
        def same(t):
            x,y=self.cell(t,v),self.cell(t,w)
            return self.both(self.imp(x,y),self.imp(y,x))
        pair_space=add(space(X),mul(add(mul(v,X),w),n))
        upper=self.labels(pair_space,self.cut,n,same)
        s,=self.variables(6225,1)
        active=lambda a:self.some(s,p,self.root(a,s))
        gate=self.close([],[active(v),active(w),-self.eq(v,w)],upper)
        return [self.every(v,X,reps),self.every(v,X,self.every(w,X,gate))]

    def goal(self,score):
        x,v,_,s=self.variables(6201,4)
        good=self.some(x,self.B,self.both(score(self.n,x,v),self.le(self.add(self.P,self.bias),x)))
        return self.some(s,self.p,self.every(v,self.X,-self.both(good,self.root(v,s))))

    def claim(self,part):
        b,proof=self.pair(part)
        assert proof==self.close([],self.conditions(),self.goal(self.score(b)))
        assert self.bounded[abs(proof)]
        print('Root and agreement bounds, actual score threshold and isolating point confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Point().check(sys.argv[1])
