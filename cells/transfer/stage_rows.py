"""Specify the target on every short menu by the chosen edit of its stage."""
from copy import copy
from edit_address import Addresses
from edit_rows import EditTuning,alignment,chosen_candidate,edit_args,picked,dy
from short import *


class StageTuning(EditTuning):
    def __init__(self,b):
        super().__init__(b)
        self.mapping[6301]=suc(sq(sq(self.mapping[6409])))
        self.count+=1

    def assemble(self,*args):
        facts=super().assemble(*args)
        return [*facts,at(D.zgt,sq(sq(self.mapping[6409])))]


class StageRows:
    def prepare_edits(self):
        super().prepare_edits()
        pu=parts(self.short_edit.inputs()[2],[0,0])
        self.addresses=Addresses(self.C,self.start0,self.stride,self.C.codes,self.T0,
                                 hyp(LT(W.Z,self.stride)),pu)
        self.short_choices=gen(self.level,self.short_edit.find(at(self.chosen_short,self.level),None))
        stats('choose the least positive code for each short edit')

    def at_stage(self,i):
        t=copy(self.little)
        t.i=i
        return t

    def at_key(self,i,a):return chosen_candidate(self.at_stage(i),None,a)

    def long_target(self,o,v):return super().target(o,v)

    def target(self,o,v):
        b=self.addresses
        i=V(8177)
        short=Ball(i,self.T0,IF(b.inside(o,i),self.at_key(i,v)))
        return AND(short,IF(b.later(o),self.long_target(o,v)))

    def guards(self):return [*super().guards(),self.addresses.pr]

    def known_short(self,o,i,v,li,where,target):
        return use(inst(proj(target,0),i,li),where)

    def put_short(self,o,i,v,li,where,candidate):
        b=self.addresses
        j=V(8177)
        other=hyp(b.inside(o,j))
        eq=b.unique(o,i,j,where,other)
        at_j=rw(eq,lambda t:self.at_key(t,v),candidate)
        matching=intro_all([(j,self.T0)],intro(other.f,at_j))
        later=b.later(o)
        impossible=absurd(b.below(i,li,where),hyp(later),self.long_target(o,v))
        return check(self.target(o,v),pair(matching,intro(later,impossible)))

    def short_exists(self,i,li,g,lg,second):
        o=self.short_offset(i,g,second)
        region=self.addresses.region(i,g,second,lg)
        v=V(8178)
        out=Bex(v,self.C.codes,AND(LT(W.Z,v),self.target(o,v)))
        def witness(lv,code):
            valid=self.put_short(o,i,v,li,region,code)
            return give(out,v,lv,pair(parts(code,[0,0]),valid))
        return get(at(self.short_choices,i),v,witness)

    def short_fit(self,i,li,g,lg,second):
        o=self.short_offset(i,g,second)
        where=self.addresses.region(i,g,second,lg)
        r=self.at_stage(i)
        c,h,x,k,w=vs(6597,5)
        v=V(6596)
        args=edit_args(r,c,h,x)
        bounds=given([LT(t,n) for t,n in args])
        selection=hyp(picked(r,c,h,x))
        requested=hyp(self.target(o,v))
        code=self.known_short(o,i,v,li,where,requested)
        now,past=split(alignment(r,None,v,c,h,x,bounds,selection,code))
        def each(proof):return intro_all([(v,r.U)],intro(requested.f,proof))
        lk,valid,lw,old=given([LT(k,h),dy(k),LT(w,r.N),r.slot(c,k,w)])
        earlier=use(inst(use(inst(past,k,lk),valid),w,lw),old)
        value=intro_all([(w,r.N)],intro(old.f,each(earlier)))
        keep=intro_all([(k,h)],intro(valid.f,value))
        done=intro_all(args,intro(selection.f,pair(each(now),keep)))
        return check(r.fits_edit(o),done)

    def short_tables(self):
        return self.scores(include_edit=False)

    def complete_scores(self):
        t=self.stages
        i,h=vs(7389,2)
        li,lh=given([LT(i,t.T),LT(h,t.M)])
        bounds=lt_le(lh,self.small_keys)
        pair0=many(hyp(self.short_tables()),(i,li),(h,lh))
        def side(second):
            parts0=split(proj(pair0,int(second)),3)
            return pack(*parts0,self.short_fit(i,li,h,bounds,second))
        result=intro_all([(i,t.T),(h,t.M)],pair(side(False),side(True)))
        return check(self.public_short.f,result)

    def target_facts(self,o):
        u,t,s,z,v=vs(6413,5)
        cmp=Ball(t,self.n,IF(self.bit_at(o,W.Z,t),self.bit_at(o,u,t)))
        others=Ball(v,self.C.codes,chain(LT(W.Z,v),self.value(o,v,s,z),-EQ(v,u),self.root_at(o,v,s)))
        values=Ball(s,self.p,Bex(z,self.p,AND(self.value(o,u,s,z),others)))
        return Ball(u,self.C.codes,chain(LT(W.Z,u),self.target(o,u),AND(cmp,values)))

    def short_facts(self):
        i,g=vs(6418,2)
        both=AND(*(self.target_facts(self.short_offset(i,g,p)) for p in (False,True)))
        return every([(i,self.T0),(g,self.C.codes)],IF(self.seen(suc(i),g),both))

    def complete_links(self):
        i,g=vs(6418,2)
        li,lg,mark=given([LT(i,self.T0),LT(g,self.C.codes),self.seen(suc(i),g)])
        both=use(many(hyp(self.short_facts()),(i,li),(g,lg)),mark)
        def side(second):
            o=self.short_offset(i,g,second)
            u=V(8179)
            def got(lu,data):
                pos,ref=split(data)
                rules=apply(inst(proj(both,int(second)),u,lu),pos,ref)
                return give(self.link(o),u,lu,pack(pos,ref,rules))
            return get(self.short_exists(i,li,g,lg,second),u,got)
        combined=intro(mark.f,pair(side(False),side(True)))
        linked=intro_all([(i,self.T0),(g,self.C.codes)],combined)
        return check(self.value_links()[0].f,linked)

    def criteria(self):
        facts=super().criteria()
        facts[facts.index(self.public_short)]=hyp(self.short_tables())
        facts[facts.index(self.value_links()[0])]=hyp(self.short_facts())
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        result=cut(self.complete_links(),cut(self.complete_scores(),proof))
        stats('realize the short edits and recover the references for both orders')
        return result
