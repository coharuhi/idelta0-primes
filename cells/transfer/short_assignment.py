"""One history supplies every short prediction, including the final shift."""
from row_shift import Stored
from formula_transfer import transfer
from history_signal import Signals
from neighbours import reverse
from canonical_edit import Representative
from short import *


class StoredHistory(Stored):
    def background(self,t,v):
        # choose_row copies this object and installs the sample coordinate.
        if not hasattr(self,'stage_bit'):return super().background(t,v)
        pos=add(mul(mul(self.d,sq(self.w)),t),v)
        return self.stage_bit(pos,self.seed)


class ShortAssignment:
    sample_class=StoredHistory

    def sample_model(self,s):
        stages=super().sample_model(s)
        self.store=V(3899)
        self.history=hist=Signals(s.b,s.bits,s.T0,V(8163),V(6556),V(6551),s.C.codes,
                                  self.clean.C.factors.vec.prediction)
        stages.beta=cache(lambda i,x:hist.beta(self.store,i,x))
        s.stage_bit=stages.beta
        s.operational=hyp(s.comparison(s.g))
        return stages

    @cache
    def selected(self,z,i,u):
        return W.sub(self.at_key(i,u),self.store,z)

    def locate_stage(self,i,k,lk):
        q=self.menu
        base=twice(mul(i,q.U))
        lo=q.lift_le(D.in_sum(base,k))
        end=add(base,twice(q.U))
        strict=H(self.C.norm(end,twice(mul(suc(i),q.U))),D.add_l(base,lk))
        hi=D.add_l(q.o,D.mul_l(q.pr,strict))
        return check(q.inside(self.at_stage(i).side(k),i),pair(lo,hi))

    def local_agreement(self,i,z,w,earlier):
        q,h=self.menu,self.history
        j,b,t=vs(3204,3)
        k=V(6563)
        where=self.locate_stage(i,k,hyp(LT(k,twice(q.U))))
        def branch(a,c):
            if a<0 or W.expr[a][:2]!=('E',j):return
            def got(lj,lb,lt,data):
                addr,pos,answer=split(data,3)
                offset,other=D.data(addr)
                assert offset==self.at_stage(i).side(k)
                post=other==self.short_offset(j,b,True)
                assert other==self.short_offset(j,b,post)
                inside=rw(flip(addr),lambda o:q.inside(o,j),q.region(j,b,post,lb))
                same=q.unique(offset,i,j,where,inside)
                def cell(f,g):
                    node=W.expr[abs(f)]
                    if node[0]!='|' or node[1]>=0:return
                    test=W.expr[-node[1]]
                    if test[0]!='<' or test[2]!=j:return
                    if f>0:return W.contrapose(cell(-g,-f),-g)
                    p=test[1]
                    src,dst=(z,w) if W.masks[-f]&W.masks[z] else (w,z)
                    assert f==AND(LT(p,j),h.beta(src,p,t))
                    lower,bit=split(hyp(f))
                    lp=H(flip(same),lower)
                    row=inst(earlier,p,lp)
                    if src!=z:
                        x=V(3800)
                        row=intro_all([(x,h.v)],reverse(inst(row,x,hyp(LT(x,h.v)))))
                    return pair(lower,cut(bit,h.move(src,dst,p,t,row)))
                src,dst=(z,w) if W.masks[abs(answer.f)]&W.masks[z] else (w,z)
                target=W.sub(answer.f,src,dst)
                proof=cut(answer,transfer(answer.f,target,cell))
                return put(c,[(j,lj),(b,lb),(t,lt)],pack(addr,pos,proof))
            return wrap_ex(hyp(a),[j,b,t],got)
        return branch

    def stable_short(self):
        h=self.history
        i,z,w,u=vs(3808,4)
        src,dest=self.selected(z,i,u),self.selected(w,i,u)
        earlier=hyp(h.prefix(z,w,i))
        after=transfer(src,dest,self.local_agreement(i,z,w,earlier),bounds=True)
        rule=intro_all([(u,h.U)],intro(src,after))
        outer=intro_all([(i,h.T),(z,h.U),(w,h.U)],intro(earlier.f,rule))
        return check(h.assumptions(self.selected)[1].f,outer)

    def total_short(self):
        h=self.history
        i,z,w,u=vs(3808,4)
        goal=Bex(u,h.U,self.selected(z,i,u))
        lookup=at(gen(self.store,self.short_choices),z,i)
        one=get(lookup,w,lambda lw,chosen:give(goal,w,lw,chosen))
        result=intro_all([(i,h.T),(z,h.U)],one)
        return check(h.assumptions(self.selected)[0].f,result)

    def fixed_short(self,ok):
        h,z=self.history,self.store
        i,u,t,w=V(3218),V(3220),V(3221),V(3835)
        li,lu,chosen=given([LT(i,h.T),LT(u,h.U),self.at_key(i,u)])
        a=V(3836)
        pick=hyp(self.at_key(self.level,a))
        least=Representative(self.short_edit).prove(None,a,pick)
        canon=use(at(gens([self.level,a],intro(pick.f,least)),i,u),chosen)
        def got(lw,data):
            key,stored=split(data)
            from book import first_unique
            same=first_unique(w,u,key,chosen)
            record=rw(same,lambda v:h.matches(z,i,v),stored)
            return h.fixed(z,i,u,t,lu,record,canon)
        exact=get(inst(ok,i,li),w,got)
        rule=intro(chosen.f,intro_all([(t,self.P)],exact))
        return check(self.beta_laws()[0].f,intro_all([(i,h.T),(u,h.U)],rule))

    def guards(self):return [*super().guards(),self.history.room]

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.beta_laws()[0])
        return facts

    def shown(self):
        # The intermediate counter laws now use a locally chosen history.
        # Export just the collision implication, where that choice is hidden.
        return []

    def complete(self,proof):
        proof=super().complete(proof)
        h=self.history
        stored=h.run(self.selected,self.total_short(),self.stable_short())
        stored=cut(product(h.pw,at(D.zgt,h.h)),stored)
        def got(lz,ok):return cut(self.fixed_short(ok),proof)
        result=get(stored,self.store,got)
        stats('construct all short assignments by one bounded history')
        return result
