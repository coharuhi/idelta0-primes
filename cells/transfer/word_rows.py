"""Supply the evaluation links for the two actual reference codes."""
from canonical_edit import Representative
from competitor_rows import ValueRoots
from palette_rows import PaletteTuning,positive_num,num,four0
from edit_capacity import Capacity
from word_canonical import Words,first_unique,within
from short import *


class WordRoots(ValueRoots):
    vector_type=Words


class WordRows:
    roots_type=WordRoots

    def short_space(self):
        v=self.C.factors.vec
        return hyp(LE(mul(self.little.b,suc(self.slot_bits)),mul(v.v,v.c)))

    def guards(self):return [*super().guards(),self.short_space()]

    def required_comparison(self,o):
        u,t=vs(6413,2)
        cmp=Ball(t,self.n,IF(self.bit_at(o,W.Z,t),self.bit_at(o,u,t)))
        return Ball(u,self.C.codes,chain(LT(W.Z,u),self.target(o,u),cmp))

    def brief_comparisons(self):
        i,g=vs(6418,2)
        both=AND(*(self.required_comparison(self.short_offset(i,g,p)) for p in (False,True)))
        return every([(i,self.T0),(g,self.C.codes)],IF(self.seen(suc(i),g),both))

    def long_comparisons(self):
        k,y=vs(6420,2)
        facts=Ball(y,self.p,self.required_comparison(self.long_offset(k,y)))
        return Ball(k,self.C.codes,IF(self.long(k),facts))

    def complete_target(self,o,comparison,extract,canonical):
        v=self.C.factors.vec
        u,z=V(6413),V(3202)
        lu,pos,ref=given([LT(u,self.C.codes),LT(W.Z,u),self.target(o,u)])
        cmp=apply(inst(comparison,u,lu),pos,ref)
        code=extract(u,ref)
        valid=canonical(u,code)
        best=-proj(hyp(v.reference(self.reference_request(o),u)),1).f
        def smaller(lz,target):
            other=extract(z,target)
            eq=first_unique(z,u,other,code)
            return L(eq,lz)
        least=prove_by_contra(best,get(hyp(best),z,smaller),pa(15,u))
        link=v.reference_link(self.reference_request(o),u,lu,pair(ref,least),valid)
        answer=intro_all([(u,self.C.codes)],intros([pos.f,ref.f],pair(cmp,link)))
        return check(self.target_facts(o),answer)

    def brief_valid(self):
        v=self.C.factors.vec
        u=V(3203)
        choice=hyp(self.at_key(self.level,u))
        canon=Representative(self.short_edit).prove(None,u,choice)
        result=v.brief(u,self.slot_bits,self.little.b,self.short_edit.inputs()[1],self.short_space(),canon)
        return close([self.level,u],[choice],result)

    def brief_links(self):
        i,g=vs(6418,2)
        li,lg,mark=given([LT(i,self.T0),LT(g,self.C.codes),self.seen(suc(i),g)])
        both=use(many(hyp(self.brief_comparisons()),(i,li),(g,lg)),mark)
        valid=self.brief_valid()
        def side(post):
            o=self.short_offset(i,g,post)
            region=self.addresses.region(i,g,post,lg)
            def extract(u,ref):return self.known_short(o,i,u,li,region,ref)
            def canon(u,ref):return law(valid,i,u,ref)
            return self.complete_target(o,proj(both,int(post)),extract,canon)
        return intro_all([(i,self.T0),(g,self.C.codes)],intro(mark.f,pair(side(False),side(True))))

    def slice_links(self):
        k,y=vs(6420,2)
        lk,tag,ly=given([LT(k,self.C.codes),self.long(k),LT(y,self.p)])
        cmp=inst(use(inst(hyp(self.long_comparisons()),k,lk),tag),y,ly)
        o=self.long_offset(k,y)
        def extract(u,ref):
            later=use(proj(ref,1),self.addresses.long(k,self.p,y))
            return use(many(later,(k,lk),(y,ly)),refl(o))
        point=self.complete_target(o,cmp,extract,self.C.factors.vec.packed_word)
        return intro_all([(k,self.C.codes)],intro(tag.f,intro_all([(y,self.p)],point)))

    def criteria(self):
        facts=super().criteria()
        facts[facts.index(hyp(self.short_facts()))]=hyp(self.brief_comparisons())
        facts[facts.index(hyp(self.long_facts()))]=hyp(self.long_comparisons())
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        brief=check(self.short_facts(),self.brief_links())
        long=check(self.long_facts(),self.slice_links())
        v=self.C.factors.vec
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        proof=cut(room,cut(brief,cut(long,proof)))
        stats('derive the polynomial value links for each actual reference')
        return proof


class WordTuning(PaletteTuning):
    def __init__(self,b):
        super().__init__(b)
        self.count+=1
        self.brief=Capacity(self.g).lemma(short_length=True)

    def assemble(self,*args):
        facts=super().assemble(*args)
        large,pl,_,match,paid,_,top=self.footprint
        ph=product(positive_num(6),lt_le(positive_num(64),large))
        length=law(self.brief,self.h,self.H0,self.X,self.U,self.w,ph,pl,top,match,paid,self.wide,refl(self.w))
        return [*facts,le_le(length,facts[-2])]
