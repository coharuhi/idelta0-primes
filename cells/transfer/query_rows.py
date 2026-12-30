"""Use the actual signed tests at every reader address and score position."""
from query_cell import QueryCell
from seed_action import rearrange,reflect
from neighbours import iff,together,reverse
from short import *


class QueryRows:
    def prepare_advice(self):
        C=self.C
        o,r=vs(6300,2)
        v=C.factors.vec
        self.menu=QueryCell(C,o,r,C.codes,self.T0,self.p,hyp(LT(W.Z,r)),v.pu,v.pp)
        s=self.sample
        s.reference_hit=self.reference_hit
        s.public=hyp(s.public_scores())
        super().prepare_advice()

    @cache
    def question(self,k,a,b,t,post):
        if k==2:
            x=add(mul(b,self.P),t)
            query=self.sample.ask(a,x,post)
        else:query=self.stages.ask(a,b,t,bool(k),post)
        return query if post else -query

    @cache
    def correctness(self,k,a,b,t,post):
        if k==2:return self.sample.correct(a,add(mul(b,self.P),t),post)
        return self.stages.correct(a,b,t,bool(k),post)

    @cache
    def reference_hit(self,o,t):return self.menu.read(o,t,self.correctness)

    @cache
    def query(self,o):return cache(lambda t:self.menu.read(o,t,self.question))

    def bit_at(self,o,v,t):
        if v==W.Z:return self.reference_hit(o,t)
        return super().bit_at(o,v,t)

    def score_reader(self,I):
        C=self.C
        o=I.o
        ref=Indicator(C,lambda t:self.reference_hit(o,t))
        family=C.sum('reference scores',[],I.ln,ref,2)
        reference=C.family(gen(o,family))
        candidates=C.family(self.raw_family)
        return lambda s,u:reference(s) if u==W.Z else candidates(s,u)

    def public_from_menu(self):
        h,y=vs(7128,2)
        t=V(6305)
        lh,ly,lt=given([LT(h,self.cap),LT(y,self.p),LT(t,self.P)])
        def side(post):
            correct=hyp(self.correctness(2,h,y,t,post))
            score=self.menu.insert(2,post,h,y,t,lt_le(lh,self.fits),ly,lt,self.correctness,correct)
            return intro(correct.f,score)
        body=pair(side(False),side(True))
        return intro_all([(h,self.cap),(y,self.p),(t,self.P)],body)

    def points_from_menu(self):
        i,h,u=vs(7389,3)
        s=self.stages
        li,lh,lu=given([LT(i,s.T),LT(h,s.M),LT(u,self.P)])
        def row(k):
            def side(post):
                correct=hyp(self.correctness(k,i,h,u,post))
                score=self.menu.insert(k,post,i,h,u,li,lt_le(lh,self.small_keys),lu,self.correctness,correct)
                return intro(correct.f,score)
            return intro_all([(u,self.P)],pair(side(False),side(True)))
        return intro_all([(i,s.T),(h,s.M)],pair(row(0),row(1)))

    def beta_laws(self):
        i,y,u,t=vs(3218,4)
        v=self.C.factors.vec
        def exact(key,limit,code,beta):
            hit=Ball(t,self.P,iff(beta,v.prediction(u,t)))
            return every([(key,limit),(u,v.U)],IF(code,hit))
        short=exact(i,self.T0,self.at_key(i,u),self.stages.beta(i,t))
        long=exact(y,self.p,self.slice_code(y,u),self.sample.beta(add(mul(y,self.P),t)))
        return given([short,long])

    def duplicate_signal(self):
        v=self.C.factors.vec
        t,x,w,a,u=vs(3222,5)
        lt=hyp(LT(t,self.P))
        def same(t):return iff(v.prediction(u,t),v.prediction(u,add(self.P,t)))
        def got(lx,lw,eq):
            def value(la,eval_a):
                one,two=[v.prediction_at(u,x,lx,w,lw,post,a,la,eval_a) for post in (False,True)]
                return rw(flip(eq),same,together(one,reverse(two)))
            return get(v.total(v.entry(u),x,lx),a,value)
        return gen(u,intro_all([(t,self.P)],v.divide(t,lt,x,w,got)))

    def interpret(self):
        q=self.menu
        decoder=split(q.theorem(self.question),3)
        twice0=self.duplicate_signal()
        short,long=self.beta_laws()
        o,u,t=V(3227),V(6413),V(6414)
        lu=hyp(LT(u,self.C.codes))
        ref=hyp(self.target(o,u))
        hit=hyp(self.reference_hit(o,t))
        def got(k,post,a,b,s,la,lb,ls,addr,pos,value):
            row=q.offset(k,a,b)
            actual=rw(addr,lambda y:self.target(y,u),ref)
            if k==2:
                later=use(proj(actual,1),self.addresses.long(a,self.p,b))
                chosen=use(many(later,(a,la),(b,lb)),refl(row))
                exact=use(many(long,(b,lb),(u,lu)),chosen)
            else:
                where=self.addresses.region(a,b,bool(k),lb)
                chosen=self.known_short(row,a,u,la,where,actual)
                exact=use(many(short,(a,la),(u,lu)),chosen)
            beta=inst(exact,s,ls)
            if post:beta=together(beta,inst(at(twice0,u),s,ls))
            asked=proj(many(decoder[k],(a,la),(b,lb),(s,ls)),int(post))
            match=rearrange(reverse(asked),beta)
            result=use(proj(match,0),value)
            loc=q.index(s,post)
            moved=rw(flip(addr),lambda z:self.bit_at(z,u,loc),result)
            return rw(flip(pos),lambda y:self.bit_at(o,u,y),moved)
        same=intro(hit.f,q.each(hit,got))
        comparison=intro_all([(t,self.n)],same)
        rule=intros([LT(W.Z,u),ref.f],comparison)
        return gen(o,check(self.required_comparison(o),intro_all([(u,self.C.codes)],rule)))

    def criteria(self):
        facts=super().criteria()
        for h in [self.sample.public,hyp(self.short_points()),hyp(self.brief_comparisons()),
                  hyp(self.long_comparisons())]:facts.remove(h)
        return [*facts[:2],*self.beta_laws(),*facts[2:]]

    def complete(self,proof):
        proof=super().complete(proof)
        points=check(self.short_points(),self.points_from_menu())
        public=check(self.sample.public.f,self.public_from_menu())
        result=cut(points,cut(public,proof))
        decode=self.interpret()
        k,y=vs(6420,2)
        exact=at(decode,self.long_offset(k,y))
        long=intro_all([(k,self.C.codes)],intro(self.long(k),intro_all([(y,self.p)],exact)))
        i,g=vs(6418,2)
        both=pair(*(at(decode,self.short_offset(i,g,p)) for p in (False,True)))
        brief=intro_all([(i,self.T0),(g,self.C.codes)],intro(self.seen(suc(i),g),both))
        combined=cut(check(self.long_comparisons(),long),cut(check(self.brief_comparisons(),brief),result))
        v=self.C.factors.vec
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        stats('recover the signed tests and compare both reference score rows')
        return cut(room,combined)
