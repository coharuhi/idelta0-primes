"""Use the bits of a hole as coefficients over the same field as the readers."""
from column_polynomial import *
from colours import Palette
from types import SimpleNamespace


class Painted(Palette):
    def __init__(self,v,N,X):
        self.v,self.p,self.N,self.X=v,v.p,N,X

    def source(self,h):
        v=self.v
        return lambda j,i:v.bits.bit(self.X,h,add(mul(v.v,j),i))

    def raw(self,s,h,z):return self.v.evaluate(self.source(h),s,z)

    def inputs(self,H,d):
        v=self.v
        return given([v.b.place(H,self.X),LE(self.N,self.X),LE(H,mul(v.v,v.c)),LE(v.c,d)])

    def total(self):
        v=self.v
        s,h,z=vs(7773,2)+[V(7772)]
        ls=hyp(LT(s,v.p))
        goal=Bex(z,v.p,self.raw(s,h,z))
        choose=get(v.total(self.source(h),s,ls),z,lambda l,at_s:give(goal,z,l,at_s))
        proof=intro_all([(h,self.N),(s,v.p)],choose)
        return check(self.defined(),proof)

    def same(self,H,h,k,lh,lk,place,range0,room,same):
        v=self.v
        a=V(7088)
        j,i=vs(3133,2)
        la=hyp(LT(a,H))
        def locate(_,li,eq):
            low,_=D.under(v.v,a,v.pv,j,i,li,eq)
            big=hyp(LE(v.c,j))
            above=le_le(D.times_l(v.pv,big),low)
            lj=prove_by_contra(big.f,lt_le(la,room),above)
            bits=many(same,(j,lj),(i,li))
            def common(t):return iff(v.bits.bit(self.X,h,t),v.bits.bit(self.X,k,t))
            return rw(flip(eq),common,bits)
        both=wrap_ex(at(use(at(D.div,v.v),v.pv),a),[j,i],locate)
        sep=v.bits.separate(self.X,H,place)
        all_bits=intro_all([(a,H)],both)
        return use(many(sep,(h,lt_le(lh,range0)),(k,lt_le(lk,range0))),all_bits)

    def separate(self,H,F):
        v=self.v
        place,range0,room,bound=self.inputs(H,F.d)
        f,s,z,h,k=vs(7775,5)
        lh,lk,diff=given([LT(h,self.N),LT(k,self.N),-EQ(h,k)])
        left0,right0=self.source(h),self.source(k)
        both=hyp(v.equivalent(left0,right0))
        eq=self.same(H,h,k,lh,lk,place,range0,room,both)
        apart=prove_by_contra(both.f,eq,diff)
        tail=v.under(left0,right0,F.d,bound)
        found=apply(v.cover(left0,right0,F.d),apart,tail)
        def polynomial(lf,data):
            deg,roots=split(data)
            hit=hyp(self.collision(s,h,k,z))
            ls,lz=given([LT(s,v.p),LT(z,v.p)])
            root=apply(many(roots,(s,ls),(z,lz)),parts(hit,[0,0]),parts(hit,[1,0]))
            covered=intro_all([(s,v.p),(z,v.p)],intro(hit.f,root))
            return give(self.exception(F,h,k),f,lf,pair(deg,covered))
        proof=intro_all([(h,self.N),(k,self.N)],intro(diff.f,get(found,f,polynomial)))
        return check(self.separation(F),proof)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    v=Columns(b,Radix(b,0),*args)
    H,X,N,d=vs(3135,4)
    palette=Painted(v,N,X)
    F0=SimpleNamespace(U=v.U,d=d,at_degree=v.degree,zero=v.vanishes)
    hs=[*v.inputs(),v.ops.field,v.ops.xor,*palette.inputs(H,d)]
    proof=pair(palette.total(),palette.separate(H,F0))
    finish(close([*args,H,X,N,d],hs,proof))


if __name__=='__main__':prove(*sys.argv[1:])
