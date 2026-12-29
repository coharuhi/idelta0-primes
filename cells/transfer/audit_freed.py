"""Read the choice obstruction as formulas about one binary relation."""
from audit_drift import Audit
import sys


class Choice(Audit):
    def __init__(self):
        super().__init__()
        self.codes=self.X
        self.steps,self.err,self.mark,self.long_mark=self.variables(6000,4)

    def inputs(self):
        cost=self.le(self.add(self.four(self.mul(self.steps,self.err)),self.double(self.err)),self.E)
        return [*super().inputs(),cost]

    def parameters(self):return [*super().parameters(),self.steps,self.err,self.mark,self.long_mark]
    def seen(self,i,g):return self.rel(self.add(self.mark,i),g)

    def structure(self):
        i,g,r,s,u=self.variables(6010,5)
        each,R,imp=self.every,self.rel,self.imp
        inc,add=self.inc,self.add
        ex,both=self.some,self.both
        low=each(g,self.codes,imp(self.seen(self.zero,g),each(u,self.P,imp(R(g,u),R(inc(g),u)))))
        def pol(a,b,c,d):
            pair=lambda x,y:both(imp(R(a,u),R(x,u)),imp(R(b,u),R(y,u)))
            return each(u,self.P,self.either(pair(c,d),pair(d,c)))
        v=self.double(self.one)
        plus=pol(g,add(g,v),r,s)
        minus=pol(inc(r),inc(s),inc(g),add(inc(g),v))
        frame=ex(r,self.codes,ex(s,self.codes,self.conj(self.seen(i,r),self.seen(i,s),plus,minus)))
        more=each(i,self.steps,each(g,self.codes,imp(self.seen(inc(i),g),frame)))
        return [low,more]

    def data(self,l,r,a):
        c,u,omega=self.variables(6054,3)
        each,R,imp=self.every,self.rel,self.imp
        inc,ex=self.inc,self.some
        def links(s,v,t,w):
            j,g=self.variables(6052,2)
            f=R(self.address(s,j),v)
            h=R(self.address(t,j),w)
            left=each(j,self.P,imp(f,R(g,j)))
            right=each(j,self.P,imp(R(inc(g),j),h))
            return each(omega,self.limit,ex(g,self.codes,self.conj(self.seen(self.steps,g),left,right)))
        k=self.address(c,u)
        long=each(u,self.P,self.both(self.lt(k,self.codes),R(self.long_mark,k)))
        pre=links(l,a,c,omega)
        post=links(inc(c),omega,r,a)
        return ex(c,self.codes,self.conj(long,pre,post))

    def bridges(self):
        j,t,a=self.variables(6057,3)
        def side(post):
            s,r=self.slot(j,t,post),self.slot(j,self.inc(t),post)
            if post:s,r=r,s
            return self.every(j,self.J if post else self.inc(self.J),
                     self.every(t,self.w,self.every(a,self.L,self.data(s,r,a))))
        return [side(False),side(True)]

    def raw(self,b):
        k,=self.variables(6004,1)
        return self.counter('test rows',b,[k],self.limit,self.one,
                            lambda x,v:self.bit(self.rel(k,x),v))

    def failures(self,c):
        x,y,i,g,k=self.variables(6020,5)
        def gain(a,b,n,h):
            excess=self.lt(self.add(y,h),x)
            data=self.conj(c(n,x,a),c(n,y,b),excess)
            return self.some(x,self.B,self.some(y,self.B,data))
        bias=self.double(self.err)
        plus=lambda r:self.add(r,self.double(self.one))
        first=gain(g,plus(g),self.P,bias)
        last=gain(plus(self.inc(g)),self.inc(g),self.P,bias)
        member=self.both(self.seen(self.inc(i),g),self.either(first,last))
        short=self.some(i,self.steps,self.some(g,self.codes,member))
        high=gain(k,self.add(k,self.P),self.limit,self.double(self.mul(self.p,self.err)))
        long=self.some(k,self.codes,self.both(self.rel(self.long_mark,k),high))
        return self.either(short,long)

    def claim(self,part):
        a,b,c,rest=self.unpair(part,4)
        row=self.rows(a)
        self.columns(b)
        raw=self.raw(c)
        hypotheses=[*self.hypotheses(row),*self.structure(),*self.bridges()]
        assert rest==self.close([],hypotheses,self.failures(raw)),'choice mismatch'
        assert self.bounded[abs(rest)]
        print('Paired comparisons, free-row tables and both local gains confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Choice().check(sys.argv[1])
