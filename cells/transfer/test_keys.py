"""Decode a public mask-test index into a stage, order, prefix and mask."""
from place_products import *
from triple import split_digit


class Keys:
    def __init__(self,C,L,w):
        self.C,self.L,self.w=C,L,w

    def bank(self,j,post):return suc(twice(j)) if post else twice(j)

    def slot(self,j,t,post):
        return add(mul(self.bank(j,post),suc(self.w)),t)

    def index(self,j,t,a,post):
        return add(mul(self.L,self.slot(j,t,post)),a)

    def side(self,post):return W.O if post else W.Z

    def align(self,j,post):
        return self.C.norm(add(mul(twice(W.O),j),self.side(post)),self.bank(j,post))

    def theorem(self):
        j,t,a,i,v,b=vs(2900,6)
        L,w=self.L,self.w
        pos,lt,la,lv,lb=gs=given([LT(W.Z,L),LT(t,suc(w)),LT(a,L),LT(v,suc(w)),LT(b,L)])
        def compare(p,q):
            same=hyp(EQ(self.index(j,t,a,p),self.index(i,v,b,q)))
            c,d=self.bank(j,p),self.bank(i,q)
            slot=self.slot(j,t,p)
            other=self.slot(i,v,q)
            block,mask=split_digit(pos,slot,other,a,b,la,lb,same)
            def reverse0(x,y):return lift(pa(12,x,suc(w)),lambda z:add(z,y))
            aligned=combine(flip(reverse0(c,t)),block,reverse0(d,v))
            bank,prefix=split_digit(at(D.zgt,w),c,d,t,v,lt,lv,aligned)
            bits=combine(self.align(j,p),bank,flip(self.align(i,q)))
            lp=[at(D.zgt,W.O),next_gt(W.O)]
            stage,side=split_digit(lp[0],j,i,self.side(p),self.side(q),lp[p],lp[q],bits)
            if p==q:return intro(same.f,pack(stage,prefix,mask))
            eq=flip(side) if p else side
            return prove_by_contra(same.f,H(flip(eq),pa(6)),pa(15,W.Z))
        return close([j,t,a,i,v,b],gs,pack(*(compare(p,q) for p in (False,True) for q in (False,True))))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    L,w=vs(2906,2)
    C=SimpleNamespace(norm=setup_normal()[0])
    finish(gens([L,w],Keys(C,L,w).theorem()))


if __name__=='__main__':prove(*sys.argv[1:])
