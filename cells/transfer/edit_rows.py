"""Apply the bit coding proof to the least edits of the concrete readers."""
from edit_capacity import Capacity
from edit_realize import Edited,EditPlaces,Growth,chosen_candidate,matches,edit_args,picked,dy
from tuning import Tuning,positive_num
from short import *


class EditTuning(Tuning):
    def __init__(self,b):
        super().__init__(b,True,True)
        self.mapping[8163]=self.h
        self.count+=8
        self.edits=Capacity(self.g).lemma(bounds=True)

    def assemble(self,*args):
        facts=super().assemble(*args)
        large,pl,_,match,paid,_,top=self.footprint
        pos=lt_le(positive_num(64),large)
        ph=product(positive_num(6),pos)
        bounds=law(self.edits,self.h,self.H0,self.X,self.U,self.w,
                   ph,pl,top,match,paid,self.wide,refl(self.w))
        return [*facts,*split(bounds,8)]


def alignment(reader,j,a,c,h,x,bounds,selection,ref):
    compatible=proj(ref,0)
    all_edits=proj(compatible,1)
    here=many(all_edits,*zip([c,h,x],bounds))
    return check(matches(reader,j,a,c,h,x),use(here,selection))


class EditedRows:
    def prepare_edits(self):
        super().prepare_edits()
        places=EditPlaces(Growth(self.sample.b)).lemma()
        self.slot_bits=t=V(8163)
        self.long_edit=Edited(self.big,suc(suc(suc(suc(t)))),self.big.L,places)
        self.short_edit=Edited(self.little,t,self.big.L,places)
        j=V(6485)
        entry=self.long_edit.find(self.chosen_long,j)
        _,a,_=W.expr[entry.f]
        u=V(6486)
        goal=Bex(u,self.C.codes,self.desired(j,u))
        supplied=get(entry,a,lambda la,d:give(goal,a,la,d))
        self.columns=intro_all([(j,self.cols)],supplied)
        self.aligned_long=self.long_fit()
        stats('construct each long column from the selected edit')

    def all_args(self):return [*super().all_args(),self.slot_bits]

    def guards(self):
        long=self.long_edit.inputs()
        pl,positive,code,fit=self.short_edit.inputs()
        assert code.f==long[2].f
        size=hyp(EQ(self.big.b,mul(self.cols,self.big.width())))
        return [*super().guards(),*long,pl,positive,fit,size]

    def desired(self,j,a):return chosen_candidate(self.big,j,a)

    def long_fit(self):
        r=self.big
        c,h,x,k,w=vs(6597,5)
        j,a=vs(6595,2)
        args=edit_args(r,c,h,x)
        bounds=given([LT(t,n) for t,n in args])
        selection=hyp(picked(r,c,h,x))
        requested=hyp(self.desired(j,a))
        both=alignment(r,j,a,c,h,x,bounds,selection,requested)
        now,past=split(both)
        def each(proof):
            return intro_all([(j,self.cols),(a,r.U)],intro(requested.f,proof))
        lk,valid,lw,old=given([LT(k,h),dy(k),LT(w,r.N),r.slot(c,k,w)])
        earlier=use(inst(use(inst(past,k,lk),valid),w,lw),old)
        value=intro_all([(w,r.N)],intro(old.f,each(earlier)))
        keep=intro_all([(k,h)],intro(valid.f,value))
        done=intro_all(args,intro(selection.f,pair(each(now),keep)))
        return check(r.fits_edit(None),done)

    def criteria(self):
        facts=super().criteria()
        for rule in (self.columns,self.aligned_long):facts.remove(hyp(rule.f))
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        return cut(self.columns,cut(self.aligned_long,proof))
