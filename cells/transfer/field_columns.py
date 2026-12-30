"""One entire field digit from each column. The number of columns is
chosen by division so there is room for the polynomial on each slice."""
from stage_rows import StageTuning
from column_room import ColumnsRoom,positive_num,four0,num
from reader_output import Output
from short import *


class FieldOutput(Output):
    def width(self):return four0(V(8163)) if self.is_long else self.b
    def coverage(self):return LE(self.b,mul(self.t.cols,self.width()))


class FieldRows:
    writer_type=FieldOutput

    def guards(self):
        v=self.big.width()
        size=mul(self.cols,v)
        vector=mul(v,suc(self.r))
        return [*super().guards(),hyp(LT(size,self.big.L)),hyp(LE(vector,self.C.H))]


class FieldTuning(StageTuning):
    def __init__(self,b):
        super().__init__(b)
        self.cols=V(6480)
        self.mapping[6480]=self.cols
        self.witnesses.append(self.cols)
        self.count+=2
        self.widths=ColumnsRoom(b).lemma()

    def choose_more(self,fn):
        large,pl,_,match,paid,_,top=self.footprint
        pos=lt_le(positive_num(64),large)
        ph=product(positive_num(6),pos)
        bounds=law(self.widths,self.h,self.H0,self.U,self.w,ph,match,paid,refl(self.w))
        self.pv,_,self.available,self.vector,choose=split(bounds,5)
        def select(_,record):
            self.positive,self.cover,self.slice=split(record,3)
            return fn()
        return get(choose,self.cols,select)

    def assemble(self,*args):
        facts=super().assemble(*args)
        # Keep the two readers' state spaces. Replace the column count,
        # field width, bit storage requirement and coverage proof together.
        original,edits,stride=facts[:56],facts[56:64],facts[64]
        original[-1]=self.positive
        long,_,top,_,short,ps,brief,_=edits
        pH=parts(self.footprint[1],[0,0])
        space=self.b.derive(suc(self.H0),self.readers[1],one_le(pH),P.scale(num(14),pa(5,self.H0)))
        larger=lt_le(next_gt(self.H0),space)
        fit=le_lt(self.available,larger)
        return [*original,long,self.pv,top,fit,short,ps,brief,self.cover,stride,self.slice,self.vector]
