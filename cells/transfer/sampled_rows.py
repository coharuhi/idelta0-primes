"""Evaluate sample rows from their arithmetic address, without a table."""
from test_keys import split_digit
from long_tests import within
from short import *


class Sampled:
    def prepare_assignment(self,s):
        result=super().prepare_assignment(s)
        self.C.probe=self.probe
        return result

    def sampled(self,l,u,a):
        return self.stages.test(self.stages.T,self.test_key(l,a),W.Z,u,'plain')

    def lower(self,k,a):
        l,u=vs(2914,2)
        hit=AND(EQ(k,self.address(l,u)),self.sampled(l,u,a))
        return some([(l,self.p),(u,self.P)],hit)

    def upper(self,k,a):
        return AND(LE(self.C.below(),k),R(k,a))

    def probe(self,k,a):return OR(self.lower(k,a),self.upper(k,a))

    def sample_row(self):
        l,u,a,i,v=vs(2916,5)
        ll,lu=given([LT(l,self.p),LT(u,self.P)])
        k=self.address(l,u)
        sample=self.sampled(l,u,a)
        pos=self.C.high[3]
        eq=lift(pa(12,self.P,l),lambda z:add(z,u))
        inside=L(eq,within(pos,ll,lu))
        inside=H(pa(12,self.P,self.p),inside)
        outside=hyp(self.upper(k,a))
        def unpacked(li,lv,data):
            same,hit=split(data)
            reverse=lift(pa(12,i,self.P),lambda z:add(z,v))
            aligned=combine(eq,same,reverse)
            col,seed=split_digit(pos,l,i,u,v,lu,lv,aligned)
            here=rw(flip(col),lambda j:self.sampled(j,v,a),hit)
            return rw(flip(seed),lambda s:self.sampled(l,s,a),here)
        yes=wrap_ex(hyp(self.lower(k,a)),[i,v],unpacked)
        no=absurd(inside,proj(outside,0),sample)
        found=cases(hyp(self.probe(k,a)),yes,no)
        direct=put(self.lower(k,a),[(l,ll),(u,lu)],pair(refl(k),hyp(sample)))
        proof=pair(intro(self.probe(k,a),found),intro(sample,ors(direct,outside.f)))
        return close([l,u,a],[ll,lu],proof)

    def actual_rows(self,post):
        j,t,a,z,u=vs(7452,5)
        args=[(j,self.J if post else suc(self.J)),(t,suc(self.w)),(a,self.L),(u,self.P)]
        lj,lt,_,lu=given([LT(i,n) for i,n in args])
        room=self.room_for_slot(j,t,post,lj,lt)
        entry=law(self.sample_row(),self.slot(j,t,post),u,a,room,lu)
        return check(self.local_table(post),intro_all(args,entry))

    def criteria(self):
        facts=super().criteria()
        for p in (False,True):facts.remove(hyp(self.local_table(p)))
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        for p in (False,True):proof=cut(self.actual_rows(p),proof)
        stats('construct all mask-sample rows inside the operational counters')
        return proof
