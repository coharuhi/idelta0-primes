"""Reconstruct the endpoint and the fresh-label premise."""
from audit_mask import Choose
import sys


class Last(Choose):
    def __init__(self):
        super().__init__()
        self.A,=self.variables(4860,1)

    def parameters(self):return [self.K,self.A]
    def three(self,t):return self.add(self.double(t),t)
    def four(self,t):return self.double(self.double(t))
    def sixteen(self,t):return self.four(self.four(t))
    def ratio(self):return self.le(self.four(self.A),self.three(self.K))
    def inputs(self):return [*super().inputs()[:2],self.ratio()]

    def fresh(self,o,s,n):
        r,x=self.variables(4600,2)
        f=lambda t:self.rel(self.add(o,t),x)
        return self.some(x,n,self.both(f(s),-self.some(r,s,f(r))))

    def terminal(self,k):
        u,o,d,r,l,v,s=self.variables(4861,7)
        a,b=self.variables(4600,1)[0],self.variables(4602,1)[0]
        all0,ex,imp=self.every,self.some,self.imp
        K,q,A=self.K,self.q,self.A
        labels=all0(s,l,self.fresh(v,s,A))
        good=self.conj(self.le(self.sq(r),d),self.le(K,self.add(l,r)),labels)
        valid=ex(r,K,ex(l,self.inc(K),ex(v,self.X,good)))
        row=self.address(k,u)
        hits=all0(b,q,imp(self.rel(row,b),self.fresh(o,b,q)))
        used=ex(a,q,self.rel(self.add(o,a),d))
        legal=all0(d,q,imp(used,valid))
        return all0(u,self.P,ex(o,self.X,self.both(hits,legal)))

    def claim(self,part):
        b,rest=self.pair(part)
        col=self.columns(b)
        mask,x=self.variables(4890,2)
        le=self.le(self.add(self.sixteen(x),self.P),self.sixteen(self.P))
        value=self.both(col(self.P,x,self.zero,mask),le)
        out=self.some(mask,self.q,self.some(x,self.B,value))
        assert rest==self.imp(self.terminal(self.zero),out),'endpoint mismatch'


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Last().check(sys.argv[1])
