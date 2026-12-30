"""Apply the canonical bounded choice rule to the actual padded cells."""
from slots import Slots,only_first
from cell_edges import Cells
from padded_rows import Arithmetic
from short import *


class CellSlots(Slots):
    def __init__(self,f,y,b,t,pos):
        self.cell,self.y,self.b,self.t,self.pos=f,y,b,t,pos
        super().__init__(f.K,f.tag_limit,f.N,f.seed_positive())

    def member(self,h):
        f=self.cell
        return AND(f.select.kept(self.y,h,self.t),f.member(self.b,self.t,h))

    def slot(self,s,i,h):return self.cell.slot(self.y,self.b,self.t,s,i,h)

    def inside(self,hit):
        kept,here,_,_=split(hit,4)
        return pair(kept,here)

    def separate(self,s,i,j,h,first,second,li,lj):
        _,_,start,later=split(first,4)
        _,_,start2,later2=split(second,4)
        def early(eq):
            return only_first(i,j,use(start,flip(eq)),use(start2,flip(eq)))
        def advanced(large):
            return only_first(i,j,use(later,large),use(later2,large))
        return with_le(one_le(self.pos),advanced,early)

    def passes(self,d):
        target=self.cell.passes(self.y,self.b,self.t,d)
        assert super().passes(d)==target
        return target


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=Arithmetic()
    C.X=V(1900)
    K,A,base=vs(7698,3)
    f=Cells(C,K,A,base)
    y,b,t=vs(7743,3)
    pos=hyp(LT(W.Z,t))
    body=CellSlots(f,y,b,t,pos).theorem()
    finish(close([C.X,K,A,base,*f.args(),y,b,t],[pos],body))


if __name__=='__main__':prove(*sys.argv[1:])
