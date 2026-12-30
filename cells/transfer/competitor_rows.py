"""Use actual evaluations for competitors and prove both isolation premises."""
from factor_isolation import Geometric,Isolate
from labels import Labels
from competitors import Competitors
from interpolation_rows import ColumnRoots
from edit_address import Addresses
from short import *


class ValueRoots(ColumnRoots):
    vector_type=Competitors


class Occupied(Labels):
    def __init__(self,C,make):
        self.C=C
        self.v=C.factors.vec
        x,y,a=vs(3191,3)
        rows=make('occupied multiplier labels',[x,y,a],pa(15,C.below()),self.indicator((x,y),a))
        self.occ=lambda key,k:rows(*key,k)

    def used(self,key,t,z):return self.v.used(*key,t,z)


class Isolation(Geometric):
    def __init__(self,C,owner):
        self.owner=owner
        self.vec=C.factors.vec
        super().__init__(C)

    def bit(self,v,t):return self.owner.bit_at(self.o,v,t)
    def root(self,v,s):return self.owner.root_at(self.o,v,s)
    def agree_at(self,v,w):return (v,w)
    def tag(self,v,w,t):return self.vec.fresh(v,w,t)
    def paid(self,key):return Indicator(self.C,lambda t:self.tag(*key,t))
    def make_labels(self,C):return Occupied(C,self.build)

    def prepare(self):
        Isolate.prepare(self)
        self.factors=self.C.factors
        # The decoder reads only candidate scores. Its formula is available
        # before forming the reference and the set of its competitors.
        self.owner.prepare_trial(self)
        v,w=vs(3191,2)
        rows=self.build('fresh multiplier labels',[v,w],self.ln,self.paid((v,w)))
        self.accept=lambda key:rows(*key)


class CandidateRows:
    roots_type=ValueRoots

    def isolation_class(self,C):return Isolation(C,self)

    def prepare_trial(self,I):
        self.read_score=self.C.family(gen(I.o,I.present))
        self.n=twice(self.P)
        self.init_catalog()
        self.init_recovery()
        self.level=V(6558)
        self.big=self.writer_type(self)
        self.little=self.writer_type(self,self.level)
        self.addresses=Addresses(self.C,self.start0,self.stride,self.C.codes,self.T0,None,None)

    def init_catalog(self):
        if not hasattr(self,'tape'):super().init_catalog()

    def score_reader(self,I):
        # The reference count is private to the score argument. A trial
        # never queries it, even at a syntactically unrestricted variable.
        C=self.C
        o,v=I.o,V(6200)
        ref=Indicator(C,lambda t:R(add(o,t),v))
        family=C.sum('reference scores',[v],I.ln,ref,2)
        reference=C.family(gen(o,family))
        candidates=C.family(self.raw_family)
        return lambda s,u:(reference if u==W.Z else candidates)(s,u)

    @cache
    def reference_request(self,o):return cache(lambda u:self.target(o,u))
    def query(self,o):return lambda t:R(add(o,t),W.O)

    def bit_at(self,o,v,t):
        if v==W.Z:return super().bit_at(o,v,t)
        return self.C.factors.vec.score(self.query(o),v,t)

    def value(self,o,v,s,z):return self.C.factors.vec.value(v,s,z)

    def root_at(self,o,v,s):
        return self.C.factors.vec.root(self.reference_request(o),v,s)

    def short_points(self):
        t=self.stages
        i,h,u=vs(7389,3)
        def side(post):
            o=self.short_offset(i,h,post)
            def valid(second):
                col=add(self.P,u) if second else u
                return IF(t.correct(i,h,u,post,second),self.bit_at(o,W.Z,col))
            return Ball(u,self.P,AND(valid(False),valid(True)))
        return every([(i,t.T),(h,t.M)],AND(side(False),side(True)))

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.banks)
        facts[facts.index(hyp(self.short_tables()))]=hyp(self.short_points())
        return facts

    def all_claims(self):
        o=self.isolation.o
        v=self.C.factors.vec
        pc,bound=given([LT(W.Z,v.c),LE(v.c,self.C.factors.d)])
        reps=v.repetitions(self.reference_request(o),self.C.factors.d,pc,bound)
        pairs0=v.pairs(self.reference_request(o),self.query(o),self.C.factors.d,bound)
        for proof,rule in zip([reps,pairs0],self.claim_tables):check(rule,proof)
        shape=mul(v.c,v.v)
        room=L(self.C.norm(shape,mul(v.v,v.c)),hyp(LT(shape,v.d)))
        return gen(o,cut(room,pair(reps,pairs0)))

    def scores_from_points(self,claims):
        i,h=vs(7389,2)
        t=self.stages
        li,lh=given([LT(i,t.T),LT(h,t.M)])
        both=many(hyp(self.short_points()),(i,li),(h,lh))
        def side(post):
            rules=at(claims,self.short_offset(i,h,post))
            return pack(*split(rules),proj(both,int(post)))
        return intro_all([(i,t.T),(h,t.M)],pair(side(False),side(True)))

    def complete(self,proof):
        proof=super().complete(proof)
        claims=self.all_claims()
        h,y=vs(7131,2)
        long=intro_all([(h,self.cap),(y,self.p)],at(claims,self.long_offset(h,y)))
        short=self.scores_from_points(claims)
        proof=cut(check(self.banks.f,long),cut(check(self.short_tables(),short),proof))
        stats('derive competitor covers and labels at every short and long address')
        return proof
