"""Use the field evaluation itself at every long column test."""
from algebra_rows import AlgebraTuning,Polynomials
from column_polynomial import Columns
from column_room import next_slots,positive_num,num,four0
from short import *


class ColumnRoots(Polynomials):
    vector_type=Columns


class Interpolation:
    roots_type=ColumnRoots

    def evaluated(self,a,y,i):
        v=self.C.factors.vec
        return v.bit(v.column(next_slots(V(8163)),a),y,i)

    def range_facts(self):
        m=next_slots(self.slot_bits)
        return given([LE(suc(m),self.cols),LE(m,self.r)])

    def guards(self):return [*super().guards(),*self.range_facts()]

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.constraints()[2])
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        v=self.C.factors.vec
        result=v.interpolate(next_slots(self.slot_bits),self.r,*self.range_facts())
        check(self.constraints()[2].f,result)
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        out=cut(room,cut(result,proof))
        stats('interpolate long columns from their canonical coefficient bits')
        return out


class InterpolationTuning(AlgebraTuning):
    def __init__(self,b):
        super().__init__(b)
        self.count+=2

    def assemble(self,*args):
        facts=super().assemble(*args)
        b,h,H,U=self.b,self.h,self.H0,self.U
        large,pl,_,_,paid,_,_=self.footprint
        ph=product(positive_num(6),lt_le(positive_num(64),large))
        w=self.w
        pw=product(positive_num(12),ph)
        wide=mul(num(8),w)
        pwide=product(positive_num(8),pw)
        up=le_le(D.factor(pwide,wide),D.factor(product(pwide,pwide),sq(wide)))
        start=b.derive(suc(next_slots(h)),wide,P.scale(num(5),one_le(ph)),P.scale(num(90),pa(5,h)))
        into=le_le(up,paid)
        pu=lt_le(pwide,into)
        slots=le_le(start,le_le(into,D.factor(pu,U)))
        # v*(r+1) <= H <= 8H <= cols*v
        v=four0(h)
        leading=b.derive(H,mul(num(8),H),P.scale(num(7),pa(5,H)))
        end=right(pa(12,self.cols,v),self.cover)
        fit=cancel_times(self.pv,le_le(self.vector,le_le(leading,end)))
        room=le_le(slots,le_le(weak_lt(next_gt(sq(U))),fit))
        return [*facts,room,le_le(weak_lt(next_gt(next_slots(h))),slots)]
