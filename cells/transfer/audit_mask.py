"""Reconstruct the common-mask claim with all quantifiers and hypotheses."""
from audit_digit import Digit
import sys


class Choose(Digit):
    def __init__(self):
        super().__init__()
        self.offset,=self.variables(4800,1)
        self.old=self.add(self.shift(self.add(self.S,self.q,self.mul(self.q,self.M))),
                          self.mul(self.sq(self.M),self.S))
        self.new=self.inc(self.old)

    def shift(self,r):return self.add(self.offset,r)
    def parameters(self):return [self.K,self.N]
    def inputs(self):return [f for k,f in enumerate(super().inputs()) if k!=2]

    def rows(self,a):
        f=self.tail(self.body(self.body(a)))
        assert a==self.close([self.offset,self.M],[self.le(self.M,self.limit)],f)
        return self.counter('row',f,[self.s],self.M,self.one,lambda x,v:self.bit(self.edge(self.s,x),v))

    def address(self,k,u):return self.add(self.double(u),k)

    def relabel(self,u,pre,post):
        add,rel=self.add,self.rel
        each,some,imp,both=self.every,self.some,self.imp,self.both
        r,v,s=self.variables(4600,3)
        z,=self.variables(4804,1)
        def spec(tag,src,dst):
            def used(t,x):return some(r,t,rel(add(tag,r),x))
            free=both(rel(add(tag,s),v),-used(s,v))
            fresh=each(s,self.L,imp(rel(src,s),some(v,self.L,free)))
            legal=each(z,self.L,imp(used(self.L,z),rel(dst,z)))
            return [fresh,legal]
        first=self.inc(self.new)
        return [*spec(first,self.address(pre,u),self.old),
                *spec(add(first,self.L),self.new,self.address(post,u))]

    def per_word(self,row,pre,post):
        u,=self.variables(4820,1)
        body=self.conj(*self.requirements(),*self.links(row),*self.relabel(u,pre,post))
        return self.every(u,self.P,self.some(self.offset,self.X,self.some(self.M,self.inc(self.limit),body)))

    def columns(self,b):
        k,a=self.variables(4801,2)
        return self.counter('mask',b,[k,a],self.P,self.one,
                            lambda x,v:self.bit(self.rel(self.address(k,x),a),v))

    def claim(self,part):
        a,b,rest=self.unpair(part,3)
        row=self.rows(a)
        counts=self.columns(b)
        mask,x,y=self.variables(4850,3)
        old=counts(self.P,x,self.zero,mask)
        new=counts(self.P,y,self.one,mask)
        le=self.le(self.mul(self.K,x),self.add(self.mul(self.K,y),self.double(self.P)))
        target=self.some(mask,self.L,self.some(x,self.B,self.some(y,self.B,self.conj(old,new,le))))
        assert rest==self.imp(self.per_word(row,self.zero,self.one),target),'common mask mismatch'


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Choose().check(sys.argv[1])
