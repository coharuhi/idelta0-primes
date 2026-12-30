"""Specialize the representative proof to cells of the padded relation."""
from cell_edges import Cells,Bits
from cell_slots import CellSlots
from colours import Palette,Family
from colour_count import Ranked,Selected
from roots import Roots
from applied import Applied
from short import *


class Members:
    def __init__(self,f,y,b,t):
        self.f,self.y,self.b,self.t=f,y,b,t

    def member(self,h):
        f=self.f
        return AND(f.select.kept(self.y,h,self.t),f.member(self.b,self.t,h))


class OccupiedCells(Cells):
    # The outer quotient counter uses a separate range of bound variables.
    tag_level=1
    color_level=0

    def prepare(self):
        C=self.C
        self.palette=getattr(self,"palette_type",Palette)(C,self.N,self.tags)
        self.tag_limit=p=self.palette.p
        lp=le_le(D.factor(C.high[2],p),D.factor(C.high[2],sq(p)))
        y,b,t,s=vs(7831,4)
        weight=self.ranks(y,b,t).bit(s)
        self.laws=C.sum('occupied colours of padded cells',[y,b,t,s],lp,weight,self.color_level)
        self.columns=C.family(self.laws)

    def seed_positive(self):return self.C.high[2]

    def ranks(self,y,b,t):
        col=lambda s:self.columns(y,b,t,s)
        return Ranked(self.C,self.palette,Members(self,y,b,t),col)

    def cell_tag(self,y,b,t,off,i,h):return self.ranks(y,b,t).tag(off,i,h)


class OccupiedSlots(CellSlots):
    def fill(self,sel,short,degree,separate,defined,above):
        f=self.cell
        y,b,t=self.y,self.b,self.t
        l=sel.family.l
        i=V(7686)
        li=hyp(LT(i,l))
        def ready(s,ls,final,enough):
            def picked(h,lh,member,mark,fresh):
                bottom=f.fresh(i,lambda a:f.pigeon(b,a,h))
                unit=EQ(t,W.O)
                false=H(hyp(unit),above)
                unused=intro(unit,absurd(false,pa(15,W.O),bottom))
                later=intro(above.f,pair(mark,fresh(V(7682))))
                slot=pack(*split(member),unused,later)
                return give(Bex(V(7687),self.N,self.slot(s,i,V(7687))),h,lh,slot)
            found=sel.ranked.find(s,i,final,lt_le(li,enough),picked)
            full=intro_all([(i,l)],found)
            return give(self.reaches(l),s,ls,full)
        return sel.witness(short,degree,separate,defined,ready)


def prove(C):
    K,A,base=vs(7698,3)
    y,b,t=vs(7835,3)
    C.codes,d,r,l,address=vs(7766,5)
    F=Roots(C,d,r)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    pos=hyp(LT(W.Z,t))
    local=OccupiedSlots(f,y,b,t,pos)
    chosen=local.theorem()
    stats('choose the padded members at every occupied rank')
    family=Family(local,l,address)
    lk,kh,degree,above=given([LE(l,K),LE(K,C.H),LE(d,C.H),LT(W.O,t)])
    defined,separate=given([f.palette.defined(),f.palette.separation(F)])
    sel=Selected(C,F,f.palette,family,f.ranks(y,b,t))
    attained=local.fill(sel,le_le(lk,kh),degree,separate,defined,above)
    a=V(7830)
    best=hyp(local.best(a))
    bound=use(inst(proj(best,1),l,under(lk)),attained)
    converse=close([],[above,lk,kh,degree,F.empty,F.factor,defined,separate,
                       family.total,family.disjoint],
                   pair(attained,intro_all([(a,local.limit)],intro(best.f,bound))))
    args=[K,A,base,*f.args(),y,b,t,C.codes,d,r,l,address,F.degree,F.zeros]
    return close(args,[pos],pack(f.laws,chosen,converse))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
