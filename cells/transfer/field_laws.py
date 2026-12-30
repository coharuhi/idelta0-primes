"""Use a common characteristic-two field for the projected products."""
from products import Products,negated,iff,reverse,together
from short import *
from book import Book,Radix
from types import SimpleNamespace

# The old equational writer emits ordinary equality and witness rules.
# No field rule is added to the checker.
library=Path(__file__).resolve().parents[2]/'lk/proof'
sys.path.extend(str(library/k) for k in ('library','capacity'))
from algebra import Pool
import field as F
from field import plus as plusF,times as timesF


class Field:
    def __init__(self,bits,p,v):
        self.bits,self.p,self.v=bits,p,v
        self.rules=F.ax(p)
        self.field=hyp(F.field(p))
        self.axioms=dict(zip(self.rules,split(self.field,len(self.rules))))
        self.xor=hyp(self.add_bits())

    def pool(self,inputs,start=3700):
        return Pool(self.p,self.axioms,inputs,start)

    def add_bits(self):
        x,y,z,i=vs(3033,4)
        def bit(a):return self.bits.bit(self.p,a,i)
        rule=iff(bit(z),-iff(bit(x),bit(y)))
        return every([(a,self.p) for a in (x,y,z)],IF(F.graph(self.p,'+',x,y,z),Ball(i,self.v,rule)))

    def xor_at(self,pool,a,b,i,li):
        proof=many(self.xor,*pool.args(a,b,plusF(a,b)))
        return inst(use(proof,pool.graph(plusF(a,b))),i,li)

    def added(self,pool,x,y,z,w,same):
        i=V(7088)
        li=hyp(LT(i,self.v))
        left0=self.xor_at(pool,x,y,i,li)
        right0=self.xor_at(pool,z,w,i,li)
        both=together(together(left0,negated(inst(same,i,li))),reverse(right0))
        sep=self.bits.separate(self.p,self.v,hyp(self.bits.b.place(self.v,self.p)))
        return use(many(sep,*pool.args(plusF(x,y),plusF(z,w))),intro_all([(i,self.v)],both))

    def nonzero(self,pool,a,b,diff):
        total=plusF(a,b)
        zero=hyp(EQ(pool.val(total),W.Z))
        wrong=pool.via(a,pool.vary('+',zero,b),b)
        return prove_by_contra(zero.f,wrong,diff)


class FieldProducts(Products):
    def raw(self,a,u,v):return F.graph(self.p,'*',a,u,v)

    def cancellation(self,field):
        a,b,u,v,x,y,z,w,i=vs(2508,9)
        args=[(h,self.p) for h in (a,b,u,v,x,y,z,w)]
        inputs=[(h,hyp(LT(h,p))) for h,p in args]
        pool=field.pool(inputs)
        diff=hyp(-EQ(a,b))
        factors=[(a,u,x),(b,u,y),(a,v,z),(b,v,w)]
        actual=[hyp(self.product(*r)) for r in factors]
        equal=[pool.match(timesF(c,d),e,proj(pr,0)) for (c,d,e),pr in zip(factors,actual)]
        same=hyp(Ball(i,field.v,iff(self.diff(x,y,i),self.diff(z,w,i))))
        identity=field.added(pool,x,y,z,w,same)
        width=add(self.r,self.k)
        if width!=field.v:
            eq=hyp(EQ(width,field.v))
            form=lambda h:Ball(i,h,iff(self.diff(x,y,i),self.diff(z,w,i)))
            identity=cut(rw(eq,form,hyp(form(width))),identity)
            same=hyp(form(width))
        combined=combine(pool.add(*equal[:2]),identity,flip(pool.add(*equal[2:])))
        total=plusF(a,b)
        nz=field.nonzero(pool,a,b,diff)
        product=pool.via(timesF(total,u),combined,timesF(total,v))
        result=pool.finish(pool.cancel(total,u,v,nz,product))
        proof=intro_all(args,intros([diff.f,*[pr.f for pr in actual],same.f],result))
        return check(self.cancel(),proof)

    def total_product(self,field):
        z,a,u=vs(2500,3)
        la,lu=given([LT(a,self.p),LT(u,self.p)])
        e=many(field.axioms['*t'],(a,la),(u,lu))
        hit=get(e,z,lambda l,r:give(Bex(z,self.p,self.raw(a,u,z)),z,l,r))
        return check(self.defined(),intro_all([(a,self.p),(u,self.p)],hit))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    bits=Radix(b,0)
    p,r,k=vs(3037,3)
    v=add(r,k)
    field=Field(bits,p,v)
    f=FieldProducts(SimpleNamespace(bits=bits),p,None,r,None,k,None,None,None)
    gs=[hyp(b.place(v,p)),field.field,field.xor]
    finish(close([p,r,k],gs,pair(f.total_product(field),f.cancellation(field))))


if __name__=='__main__':prove(*sys.argv[1:])
