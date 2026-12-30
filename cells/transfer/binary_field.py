"""Use the polynomial quotient and translate its digit law to indexed bits."""
from field_laws import Field,F
import algebra
from seed_action import Places,rearrange
from dyadic import Powers,dy,Bits
from neighbours import iff,together,reverse
from row_pair import negated
from book import Book,Radix
from short import *


# Keep the masks and the internal polynomial variables distinct from
# arithmetic witnesses used in the moving-digit construction.
names=dict(zip((2611,2630,2631,2640,3832,3840,3841,2750,2770,2890),
               (3961,3962,3963,3964,3965,3966,3967,3968,3969,3972)))


def upper(x):return twice(suc(x))


def digit(k,x):
    q=V(3965)
    low=mul(twice(k),q)
    slot=AND(LE(low,x),LT(x,mul(twice(k),suc(q))))
    return Bex(q,suc(x),AND(slot,LE(add(low,k),x)))


def bits_of(z,b,fn):
    i=V(3961)
    return AND(LT(z,upper(b)),Ball(i,upper(b),IF(dy(i),iff(digit(i,z),fn(i)))))


@cache
def plus(x,y,z):
    return bits_of(z,add(x,y),lambda i:-iff(digit(i,x),digit(i,y)))


@cache
def product_code(x,y,z):
    i,w,j=vs(3962,3)
    def coeff(t):
        def hit(k):
            return Bex(j,suc(t),conj(EQ(mul(k,j),t),digit(k,x),digit(j,y)))
        base=iff(digit(W.O,w),hit(W.O))
        step=iff(digit(twice(i),w),-iff(digit(i,w),hit(twice(i))))
        scan=AND(base,Ball(i,t,IF(dy(i),step)))
        return Bex(w,twice(t),AND(scan,digit(t,w)))
    return bits_of(z,mul(x,y),coeff)


def irreducible(f):
    v,g=V(3969),V(3972)
    divides=Bex(v,upper(f),product_code(g,v,f))
    return AND(LT(W.O,f),Ball(g,f,IF(LT(W.O,g),-divides)))


def modulus(p):
    f=V(3973)
    return Bex(f,twice(p),AND(LE(p,f),irreducible(f)))


@cache
def operation(p,k,x,y,z):
    if k=='+':return plus(x,y,z)
    f=V(3973)
    t,q,v=vs(3966,3)
    qr=Bex(v,upper(mul(f,q)),AND(product_code(f,q,v),plus(v,z,t)))
    return Bex(t,upper(mul(x,y)),AND(product_code(x,y,t),Bex(q,upper(t),qr)))


def install():
    F.graph=algebra.graph=operation


class BinaryField:
    def __init__(self,b,bits,p,v):
        self.b,self.bits,self.p,self.v=b,bits,p,v
        self.top=hyp(b.place(v,p))
        self.size=hyp(LT(W.O,p))
        self.f=V(3973)
        self.places=Places(b,p,v,self.top)
        self.loci=self.places.factors()
        self.power=Powers(b).least()
        self.dy=law(self.power,v,p,self.top)
        self.masks=Bits(b)

    def convert(self,x,k):
        q=V(3878)
        m=self.masks.bit(x,k)
        d=digit(k,x)
        low=mul(twice(k),q)
        odd=suc(mul(twice(W.O),q))
        lower=self.b.norm(mul(k,odd),add(low,k))
        higher=self.b.norm(mul(k,suc(odd)),mul(twice(k),suc(q)))
        def to_digit(lq,data):
            small,large=split(data)
            enough=left(lower,small)
            both=pair(le_le(D.in_sum(low,k),enough),H(higher,large))
            return give(d,q,lq,pair(both,enough))
        def to_slot(lq,data):
            inside,enough=split(data)
            both=pair(left(flip(lower),enough),H(flip(higher),proj(inside,1)))
            return give(m,q,lq,both)
        return pair(intro(m,get(hyp(m),q,to_digit)),intro(d,get(hyp(d),q,to_slot)))

    def addition(self,rule):
        x,y,z,i=vs(3033,4)
        k=V(3879)
        li=hyp(LT(i,self.v))
        entry=hyp(plus(x,y,z))
        def got(lk,body):
            place=proj(body,0)
            dy0=law(self.power,i,k,place)
            def same(a):
                mask=self.places.digits(self.bits,self.masks,a,k,i,lk,place)
                return together(mask,self.convert(a,k))
            raw=law(rule,x,y,z,k,entry,dy0)
            return together(together(same(z),raw),negated(reverse(rearrange(same(x),same(y)))))
        bits=get(inst(self.loci,i,li),k,got)
        inner=intro(entry.f,intro_all([(i,self.v)],bits))
        return intro_all([(a,self.p) for a in (x,y,z)],inner)

    def laws(self,kit):
        def ren(i):return names.get(i,i)
        src=specialize.copy('residue_field',lambda x,y:W.syntax('R',x,y),ren,directory=kit)
        core,addition=split(src)
        f,p=self.f,self.p
        lo,hi,irr=given([LE(p,f),LT(f,twice(p)),irreducible(f)])
        field=law(core,f,p,self.size,pack(self.dy,lo,hi),irr)
        ops=Field(self.bits,p,self.v)
        return check(ops.field.f,field),check(ops.xor.f,self.addition(addition))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    install()
    kit=Path(directory)
    b=Book(kit/'capacity.lk')
    p,v=vs(3880,2)
    t=BinaryField(b,Radix(b,0),p,v)
    f=t.f
    a,c=t.laws(kit)
    gs=[t.top,t.size,*given([LE(p,f),LT(f,twice(p)),irreducible(f)])]
    finish(close([p,v,f],gs,pair(a,c)))


if __name__=='__main__':prove(*sys.argv[1:])
