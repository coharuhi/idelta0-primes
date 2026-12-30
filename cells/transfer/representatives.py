"""Representatives and the converse bound for an arbitrary bounded cell."""
from applied import Applied
from slots import Slots
from colours import Palette,Family
from colour_count import Ranked,Selected
from roots import Roots
from short import *


class ColourSlots(Slots):
    def __init__(self,C,K,palette,base):
        super().__init__(K,palette.p,palette.N,C.high[2])
        self.C,self.palette,self.base=C,palette,base
        self.ranked=Ranked(C,palette,self)

    def member(self,h):return R(self.base,h)

    def mark(self,s,i,h):return self.ranked.tag(s,i,h)

    def fill(self,sel,short,degree,separate,defined):
        l=sel.family.l
        i=V(7686)
        li=hyp(LT(i,l))
        def ready(s,ls,final,enough):
            def picked(h,lh,member,mark,fresh):
                slot=pack(member,mark,fresh(V(7710)))
                return give(Bex(V(7687),self.N,self.slot(s,i,V(7687))),h,lh,slot)
            found=self.ranked.find(s,i,final,lt_le(li,enough),picked)
            full=intro_all([(i,l)],found)
            return give(self.reaches(l),s,ls,full)
        return sel.witness(short,degree,separate,defined,ready)

    def converse(self,F,family,lk,kh,degree):
        l,K=family.l,self.K
        palette=self.palette
        defined,separate=given([palette.defined(),palette.separation(F)])
        proposed=Selected(self.C,F,palette,family,self.ranked)
        actual=self.fill(proposed,le_le(lk,kh),degree,separate,defined)
        a=V(7830)
        best=hyp(self.best(a))
        lower=use(inst(proj(best,1),l,under(lk)),actual)
        bounded=intro_all([(a,self.limit)],intro(best.f,lower))
        hs=[F.empty,F.factor,defined,separate,family.total,family.disjoint]
        return close([],hs,pair(actual,bounded))


def prove(C):
    C.codes,d,r,l,address=vs(7766,5)
    N,source,base=vs(7796,3)
    K=V(4000)
    F=Roots(C,d,r)
    palette=Palette(C,N,address)
    slots=ColourSlots(C,K,palette,base)
    family=Family(slots,l,source)
    inputs=given([LE(l,K),LE(K,C.H),LE(d,C.H)])
    chosen=slots.theorem()
    stats('choose one member at every occupied rank')
    other=slots.converse(F,family,*inputs)
    args=[K,N,base,l,source,address,C.codes,d,r,F.degree,F.zeros]
    return close(args,inputs,pack(slots.ranked.laws,chosen,other))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
