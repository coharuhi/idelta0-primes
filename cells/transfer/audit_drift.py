"""Verify the exact tick, mask selection and endpoint statement."""
from audit_endpoint import Last
from audit_mask import Choose
import sys


class Audit(Last):
    def __init__(self):
        super().__init__()
        self.J,self.w,self.E=self.variables(4902,3)

    def parameters(self):return [self.K,self.N,self.A,self.J,self.w,self.E]

    def inputs(self):
        cost=self.le(self.double(self.mul(self.w,self.K,self.E)),self.P)
        budget=self.lt(self.sixteen(self.inc(self.three(self.J))),self.K)
        return [*Choose.inputs(self),self.ratio(),cost,budget]

    def address(self,k,u):return self.add(self.mul(k,self.P),u)

    def slot(self,j,t,post=False):
        side=self.inc(self.double(j)) if post else self.double(j)
        return self.add(self.mul(side,self.inc(self.w)),t)

    def hypotheses(self,row):
        j,u,a=self.variables(4905,3)
        each,imp=self.every,self.imp
        P,L,J=self.P,self.L,self.J
        def value(stage,post,mask):
            return self.rel(self.address(self.slot(stage,self.zero,post),u),mask)
        start=each(u,P,value(self.zero,False,self.zero))
        left=imp(value(j,False,self.zero),value(j,False,a))
        right=imp(value(j,True,a),value(self.inc(j),False,self.zero))
        old=each(j,self.inc(J),each(a,L,each(u,P,left)))
        new=each(j,J,each(a,L,each(u,P,right)))
        words=self.per_word(row,self.slot(j,self.w),self.slot(j,self.w,True))
        return [start,old,new,each(j,J,words),self.terminal(self.slot(J,self.w))]

    def witness(self,col):
        j,t,a,x,y=self.variables(4910,5)
        def step(post):
            s,r=self.slot(j,t,post),self.slot(j,self.inc(t),post)
            if post:s,r=r,s
            payload=self.conj(col(self.P,x,s,a),col(self.P,y,r,a),self.lt(self.add(y,self.E),x))
            return self.some(j,self.J if post else self.inc(self.J),
                   self.some(t,self.w,self.some(a,self.L,self.some(x,self.B,self.some(y,self.B,payload)))))
        return self.either(step(False),step(True))

    def claim(self,part):
        a,b,rest=self.unpair(part,3)
        row=self.rows(a)
        counts=self.columns(b)
        intended=self.close([],self.hypotheses(row),self.witness(counts))
        assert rest==intended,'unmasked induction mismatch'
        assert self.bounded[abs(rest)]
        print('All five hypotheses and the two directed changes confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Audit().check(sys.argv[1])
