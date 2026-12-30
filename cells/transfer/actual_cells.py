"""Use a bounded predicate of the padded relation in every stage test."""
from applied import Applied
from cell_edges import Cells
from joint import Joint
from placement import Ordered
from dyadic import Powers
from row_pair import iff
from short import *


class CellWindow(Ordered):
    def __init__(self,owner,post):
        super().__init__(owner.sample,owner.L,post)
        self.owner=owner

    def stage(self,j,y):return self.owner.cell_test(j,y)


class Actual(Joint):
    def make_window(self,post):return CellWindow(self,post)

    def digits(self,j,y,d):
        a=V(7512)
        s=self.sample
        at=add(mul(j,V(7430)),a)
        return Ball(a,V(7470),iff(s.bits.bit(s.X,y,at),s.bits.bit(self.q,d,a)))

    def block_rule(self,j,y,b,i):
        # The digit j+i+1 contributes digit i of the child block index.
        s=self.sample
        a,r=V(7701),V(7470)
        high=add(mul(suc(add(j,i)),V(7430)),a)
        low=add(mul(i,r),a)
        same=iff(s.bits.bit(self.cells.Q,b,low),s.bits.bit(s.X,y,high))
        return Ball(a,r,same)

    def block(self,j,y,b):
        i=V(7702)
        return Ball(i,self.J,IF(LT(add(j,i),self.J),self.block_rule(j,y,b,i)))

    def scale(self,j,t):
        return self.sample.b.place(mul(j,V(7470)),t)

    def cell_args(self):
        t,b,d=vs(7703,3)
        return [(t,suc(self.cells.Q)),(b,self.cells.Q),(d,self.q)]

    def cell_test(self,j,y):
        f=self.cells
        t,b,d=vs(7703,3)
        return every(self.cell_args(),chain(self.scale(j,t),LT(mul(b,t),f.Q),
                     self.block(j,y,b),self.digits(j,y,d),f.passes(y,b,t,d)))

    def make_cells(self):
        return Cells(self.C,self.K,self.A,V(7431))

    def prepare_cells(self):
        f=self.cells=self.make_cells()
        f.prepare()
        return f

    def prepare_windows(self):
        f=self.prepare_cells()
        self.top_cell=hyp(self.scale(self.J,f.Q))
        super().prepare_windows()
        assert self.windows.base==f.select.base
        # The code for a digit must be identical in both positions of use.
        y,d=vs(7706,2)
        assert self.digits(self.J,y,d)==self.last_digit.digit(self.J,y,d)
        power=law(Powers(self.sample.b).least(),mul(self.J,V(7470)),f.Q,self.top_cell)
        capacity=le_le(self.range_bound(),le_le(D.factor(self.inputs[0],self.K),self.lq))
        self.end_bound=cut(power,f.final(capacity,self.bits))
        self.full_block=f.initial()
        stats('construct first slots and bound last slots from high quotients')

    def all_args(self):return [*super().all_args(),*self.cells.args()]

    def guards(self):
        f=self.cells
        return [*super().guards(),self.top_cell,f.above,f.pad.pos,f.pad.room]

    def first(self):
        s=self.sample
        t,b,d,y=*vs(7703,3),V(7450)
        place=hyp(self.scale(W.Z,t))
        pos,minimal=split(place)
        def large(lt):
            at_zero=rw(flip(mul0(V(7470))),lambda i:s.b.hit(i,W.O),pair(pa(6),s.b.unit))
            return absurd(at_zero,inst(minimal,W.O,lt),EQ(W.O,t))
        unit=with_le(one_le(proj(pos,0)),large,lambda e:e)
        lb=hyp(LT(b,self.cells.Q))
        bottom=law(self.full_block,y,b,d,lb)
        passes=rw(unit,lambda v:self.cells.passes(y,b,v,d),bottom)
        result=intros([place.f,LT(mul(b,t),self.cells.Q),self.block(W.Z,y,b),
                       self.digits(W.Z,y,d)],passes)
        return intro_all([(y,s.X),*self.cell_args()],result)

    def hit_digit(self,y,ly,d,ld,digit,hit):
        Q,J=self.cells.Q,self.J
        i=V(7702)
        left=LT(add(J,i),J)
        no=absurd(hyp(left),D.in_sum(J,i),self.block_rule(J,y,W.Z,i))
        empty=intro_all([(i,J)],intro(left,no))
        pos=lt_trans(pa(6),self.cells.above)
        entry=many(hit,(Q,next_gt(Q)),(W.Z,pos),(d,ld))
        passes=apply(entry,self.top_cell,L(flip(mul0(Q)),pos),empty,digit)
        return law(self.end_bound,y,d,passes)

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.first_stage)
        facts.remove(self.at_end())
        return [*facts,self.cells.pad.total,self.cells.pad.disjoint]

    def complete(self,proof):
        result=super().complete(proof)
        assert self.first_stage.f in result.ctx and self.at_end().f not in result.ctx
        return cut(check(self.first_stage.f,self.first()),result)


def prove(C):
    t=Actual(C)
    return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
