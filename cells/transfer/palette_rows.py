"""The survivor schedule, occupancy counts and frequency proof share a palette."""
from interpolation_rows import InterpolationTuning,Columns,positive_num,num,four0
from hole_palette import Painted
from short import *


class PaletteRows:
    def make_cells(self):
        f=super().make_cells()
        f.palette_type=self.palette_for
        return f

    def palette_for(self,C,N,base):
        if not hasattr(self,'painted'):
            from book import Book,Radix
            b=Book(C.kit/'capacity.lk')
            v=Columns(b,Radix(b,0),V(6480),four0(V(8163)),V(6551),V(6409),sq(sq(C.H)))
            self.painted=Painted(v,N,C.X)
        assert self.painted.N==N
        return self.painted

    def guards(self):
        top,*sizes=self.painted.inputs(self.C.H,self.C.factors.d)
        guards=super().guards()
        assert top in guards
        return [*guards,*sizes]

    def criteria(self):
        facts=super().criteria()
        for rule in self.coloring():facts.remove(rule)
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        p=self.painted
        assert p is self.cells.palette and p is self.cells.select.palette
        first,second=self.coloring()
        total=check(first.f,p.total())
        separate=check(second.f,p.separate(self.C.H,self.C.factors))
        v=p.v
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        out=cut(room,cut(total,cut(separate,proof)))
        stats('colour every hole by its own coefficient vector')
        return out


class PaletteTuning(InterpolationTuning):
    def __init__(self,b):
        super().__init__(b)
        self.count+=3

    def assemble(self,*args):
        facts=super().assemble(*args)
        b,h,H,X=self.b,self.h,self.H0,self.X
        J,r,A,Q=self.J,self.r,self.A,self.Q
        large,pl,_,_,_,_,top=self.footprint
        ratio,stage=args[-4:-2]
        scale,_,_,_,window,_=stage
        # A Q <= H Q = 2^(h + Jr) <= X.
        width=add(h,mul(J,r))
        left0=b.derive(width,add(mul(J,self.pitch),self.w),
                       P.scale(num(11),pa(5,h)),P.scale(num(4),pa(5,mul(J,r))))
        place=law(self.g.product,h,H,pl,mul(J,r),Q,scale)
        high=self.g.monotone(width,H,mul(H,Q),X,place,top,le_le(left0,window))
        small=b.derive(mul(num(4),A),mul(num(4),H),same_le(ratio),pa(5,H))
        small=cancel_times(positive_num(4),small)
        extent=le_le(b.adj(P.scale(Q,small),mul(A,Q),mul(H,Q)),high)
        # 8 H <= cols*v < 16 H and v >= 16.
        v=four0(h)
        cover=right(pa(12,self.cols,v),le_le(D.factor(positive_num(8),H),self.cover))
        wide=b.derive(num(16),v,large,pa(5,num(48)),P.scale(num(23),pa(5,self.e)))
        fit=b.adj(P.scale(self.cols,wide),mul(num(16),self.cols),mul(self.cols,v))
        length=cancel_times(positive_num(16),le_le(fit,weak_lt(self.slice)))
        return [*facts,extent,cover,length]
