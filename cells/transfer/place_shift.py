"""Appending a lower digit leaves the higher bits in their shifted places."""
from place_products import *
import blocks as bl


class Append:
    def __init__(self,C,q,r,digit,bits,products):
        self.C,self.q,self.r,self.digit=C,q,r,digit
        self.pos=parts(digit,[0,0])
        self.bits=bits
        self.products=products
        self.quotient=self.strip()

    def strip(self):
        # The digit at p in g is the digit at q*p in g*q+d.
        C,q=self.C,self.q
        p,g,d,u,v=vs(7975,5)
        pp,ld=given([LT(W.Z,p),LT(d,q)])
        z=add(mul(g,q),d)
        at0=lift(pa(12,g,q),lambda t:add(t,d))
        lo,hi=D.under(q,z,self.pos,g,d,ld,at0)
        high=mul(q,p)
        ph=product(self.pos,pp)
        def compare(lv,digit):
            def extend(_,data):
                low,up=split(data)
                a=add(mul(self.bits.two,u),v)
                lhs=le_le(D.times_l(self.pos,low),lo)
                rhs=lt_le(hi,D.times_l(self.pos,D.discard(g,mul(p,suc(a)),up)))
                le=left(C.norm(mul(q,mul(p,a)),mul(high,a)),lhs)
                less=H(C.norm(mul(q,mul(p,suc(a))),mul(high,suc(a))),rhs)
                return D.make_digit(z,high,v,u,ph,le,less)
            new=get(digit,u,extend)
            def way(a,P0,pos,first,b,P1,second):
                old=self.bits.bit(a,P0)
                eq=law(self.bits.unique,P0,a,v,W.O,pos,lv,next_gt(W.O),first,hyp(old))
                return intro(old,rw(eq,lambda s:bl.slot(b,P1,s),second))
            return pair(way(z,high,ph,new,g,p,digit),way(g,p,pp,digit,z,high,new))
        proof=get(law(self.bits.exist,p,g,pp),v,compare)
        return close([p,g,d],[pp,ld],proof)

    def lemma(self,N,n,top,radix):
        # The word bound N is only the bound used for the search for places.
        g,d,i,p,t=vs(7980,5)
        ld,li=given([LT(d,self.q),LT(add(self.r,i),n)])
        w=Places(self.C,N,n,top)
        f=w.factors()
        first=right(pa(3,i,self.r),D.in_sum(i,self.r))
        small=le_lt(first,li)
        def low(lp,data):
            at_p=proj(data,0)
            pp=parts(at_p,[0,0])
            def high(lt,other):
                at_t=proj(other,0)
                same=self.products.times(self.r,self.q,i,p,t,self.digit,at_p,at_t)
                z=add(mul(g,self.q),d)
                before=w.digits(radix,self.bits,z,t,add(self.r,i),lt,at_t)
                move=rw(same,lambda u:iff(radix.bit(N,z,add(self.r,i)),self.bits.bit(z,u)),before)
                after=w.digits(radix,self.bits,g,p,i,lp,at_p)
                given0=law(self.quotient,p,g,d,pp,ld)
                return together(move,together(given0,reverse(after)))
            return get(inst(f,add(self.r,i),li),t,high)
        return close([g,d,i],[ld,li],get(inst(f,i,small),p,low))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    N,n,q,r=vs(7985,4)
    top,digit=given([b.place(n,N),b.place(r,q)])
    radix=Radix(b,0)
    bits=Bits(b)
    append=Append(b,q,r,digit,bits,PlaceProducts(b))
    result=append.lemma(N,n,top,radix)
    finish(close([N,n,q,r],[top,digit],result))


if __name__=='__main__':prove(*sys.argv[1:])
