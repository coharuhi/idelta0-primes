"""Evaluate the public mask test directly at every short and long query."""
from test_keys import Keys
from short import *
from row_pair import iff


class Public:
    def prepare_assignment(self,s):
        # The sample is built before the mask counters. Use the same
        # coordinates as those counters when expanding a public query.
        self.J,self.w=V(4902),V(4903)
        self.q=sq(self.K)
        self.L=prod(sq(sq(sq(self.C.H))),self.q,self.q)
        self.key_map=Keys(s.b,self.L,self.w)
        self.key_lemma=self.key_map.theorem()
        self.key_windows=[self.make_window(p) for p in (False,True)]
        s.accepts=self.accepts
        s.public=hyp(s.public_scores())
        s.operational=hyp(s.comparison(s.g))
        return super().prepare_assignment(s)

    def test_at(self,j,t,a,post,z):
        stage=suc(j) if post else j
        return self.key_windows[post].ask(j,stage,t,a,z)

    def key_side(self,f,z,post):
        j,t,a=vs(2908,3)
        args=[(j,self.J if post else suc(self.J)),(t,suc(self.w)),(a,self.L)]
        body=AND(EQ(f,self.key_map.index(j,t,a,post)),self.test_at(j,t,a,post,z))
        return some(args,body)

    def accepts(self,f,z):
        return OR(self.key_side(f,z,False),self.key_side(f,z,True))

    def local_table(self,post):
        j,t,a,z,u=vs(7452,5)
        slot=self.slot(j,t,post)
        f=self.test_key(slot,a)
        sampled=self.stages.test(self.T0,f,W.Z,u,'plain')
        table=Ball(u,self.P,iff(probe(self.C,self.address(slot,u),a),sampled))
        args=[(j,self.J if post else suc(self.J)),(t,suc(self.w)),(a,self.L)]
        return every(args,table)

    def criteria(self):
        facts=super().criteria()
        for rule in self.views:facts.remove(rule)
        return [*facts[:-2],*given([self.local_table(p) for p in (False,True)]),*facts[-2:]]

    def describe(self,post):
        j,t,a,z=vs(7452,4)
        i,v,b=vs(2911,3)
        args=[(j,self.J if post else suc(self.J)),(t,suc(self.w)),(a,self.L)]
        lj,lt,la=given([LT(x,n) for x,n in args])
        f=self.key_map.index(j,t,a,post)
        seen=self.accepts(f,z)
        asked=self.test_at(j,t,a,post,z)
        def decode(other):
            def got(_,lv,lb,data):
                eq,read0=split(data)
                rules=law(self.key_lemma,j,t,a,i,v,b,self.lpos,lt,la,lv,lb)
                rule=split(rules,4)[2*post+other]
                if post!=other:return absurd(eq,rule,asked)
                stage,prefix,mask=split(use(rule,eq),3)
                here=rw(flip(stage),lambda k:self.test_at(k,v,b,post,z),read0)
                hit=rw(flip(prefix),lambda k:self.test_at(j,k,b,post,z),here)
                return rw(flip(mask),lambda k:self.test_at(j,t,k,post,z),hit)
            return wrap_ex(hyp(self.key_side(f,z,other)),[i,v,b],got)
        forward=cases(hyp(seen),decode(False),decode(True))
        entry=put(self.key_side(f,z,post),[(j,lj),(t,lt),(a,la)],pair(refl(f),hyp(asked)))
        reverse=ors(entry,self.key_side(f,z,not post),not post)
        point=pair(intro(seen,forward),intro(asked,reverse))
        menu=intro_all([(z,self.sample.X)],point)
        table=many(hyp(self.local_table(post)),(j,lj),(t,lt),(a,la))
        return check(self.views[post].f,intro_all(args,pair(menu,table)))

    def complete(self,proof):
        proof=super().complete(proof)
        for p in (False,True):proof=cut(self.describe(p),proof)
        stats('identify each public query with its stage, order, prefix and mask')
        return proof
