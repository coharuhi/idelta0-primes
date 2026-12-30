"""Locate short requests by stage. Every later address lies outside them."""
from short import *
from types import SimpleNamespace


class Addresses:
    def __init__(self,C,o,r,U,T,pr,pu):
        self.C,self.o,self.r,self.U,self.T=C,o,r,U,T
        self.pr,self.pu=pr,pu

    def start(self,i):return add(self.o,mul(self.r,twice(mul(i,self.U))))

    def loc(self,i,g,b):
        q=twice(add(mul(i,self.U),g))
        return add(self.o,mul(self.r,suc(q) if b else q))

    def inside(self,o,i):return AND(LE(self.start(i),o),LT(o,self.start(suc(i))))

    def later(self,o):return LE(self.start(self.T),o)

    def lift_le(self,le):return D.plus_l(self.o,D.times_l(self.pr,le))

    def monotone(self,le):
        bound=D.times_r(le,self.pu)
        return self.lift_le(plus_bounds(bound,bound))

    def region(self,i,g,b,lg):
        q=add(mul(i,self.U),g)
        low=D.in_sum(mul(i,self.U),g)
        lower=plus_bounds(low,low)
        if b:lower=le_le(lower,D.in_sum(twice(q),W.O))
        high=mul(suc(i),self.U)
        eq=self.C.norm(add(mul(i,self.U),self.U),high)
        strict=H(eq,D.add_l(mul(i,self.U),lg))
        if b:
            first=D.discard(q,high,strict)
            bound=le_lt(D.add_r(first,q),D.add_l(high,strict))
            bound=L(self.C.norm(add(suc(q),q),suc(twice(q))),bound)
        else:bound=twice_lt(strict)
        proof=pair(self.lift_le(lower),D.add_l(self.o,D.mul_l(self.pr,bound)))
        return check(self.inside(self.loc(i,g,b),i),proof)

    def unique(self,o,i,j,left0,right0):
        low,high=split(left0)
        first,last=split(right0)
        goal=EQ(i,j)
        def clash(lt,lower,above):
            u,v=D.data(lt)
            gap=self.monotone(D.discard(u,v,lt))
            return absurd(above,le_le(gap,lower),goal)
        return tri(i,j,lambda l:clash(l,first,high),lambda e:e,lambda l:clash(l,low,last))

    def below(self,i,li,region):
        return lt_le(proj(region,1),self.monotone(D.discard(i,self.T,li)))

    def long(self,k,p,y):
        low=twice(mul(self.T,self.U))
        return self.lift_le(D.in_sum(low,add(mul(k,p),y)))

    def theorem(self):
        i,j,g,o,k,p,y=vs(8166,7)
        li,lg=given([LT(i,self.T),LT(g,self.U)])
        def side(b):
            hit=self.region(i,g,b,lg)
            return pair(hit,self.below(i,li,hit))
        both=intro_all([(i,self.T),(g,self.U)],pair(side(False),side(True)))
        one,other=given([self.inside(o,i),self.inside(o,j)])
        same=close([o,i,j],[one,other],self.unique(o,i,j,one,other))
        return pack(both,same,gens([k,p,y],self.long(k,p,y)))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=SimpleNamespace(norm=setup_normal()[0])
    args=vs(8173,4)
    o,r,U,T=args
    gs=given([LT(W.Z,r),LT(W.Z,U)])
    finish(close(args,gs,Addresses(C,*args,*gs).theorem()))


if __name__=='__main__':prove(*sys.argv[1:])
