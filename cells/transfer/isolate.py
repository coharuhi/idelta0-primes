"""Choose competitors by bounded minimization, without a coded list.
Each candidate is judged by the actual prefix graph on its 2p^2 bits.
"""
from agreement import *
from bias import compare_rows


class Isolate(Agreement):
    def prepare(self):
        v=V(6200)
        self.raw=self.build('competitor scores',[v],self.ln,self.raw_col(v),2)
        self.present=self.laws[-1]
        self.C.edge=self.selected

    def bit(self,v,t):return R(add(self.o,t),v)
    def raw_col(self,v):return Indicator(self.C,lambda t:self.bit(v,t))
    def root(self,v,s):return R(add(add(self.o,self.n),s),v)

    def good(self,v):
        b=V(6201)
        return Bex(b,self.C.B,AND(self.raw(v).graph(self.n,b),LE(self.threshold,b)))

    def eligible(self,s,v):return AND(self.good(v),self.root(v,s))

    def none(self,s,i):
        u=V(6202)
        return Ball(u,i,-self.eligible(s,u))

    def pick(self,s,v):return AND(self.eligible(s,v),self.none(s,v))

    def selected(self,t,s):
        v=V(6203)
        return Bex(v,self.C.codes,AND(self.pick(s,v),self.bit(v,t)))

    def duplicate(self,i,j):
        v=V(6203)
        return Bex(v,self.C.codes,AND(self.pick(i,v),self.pick(j,v)))

    def isolated(self):
        s=V(6204)
        return Bex(s,self.p,self.none(s,self.C.codes))

    def least(self,no):
        s,u,v,i=V(6204),V(6202),V(6205),V(6206)
        ls=hyp(LT(s,self.p))
        def present(i):return Bex(v,i,self.pick(s,v))
        def inv(i):return OR(self.none(s,i),present(i))
        def void(n,proof):return intro_all([(u,n)],proof)
        base=void(W.Z,absurd(hyp(LT(u,W.Z)),pa(5,u),-self.eligible(s,u)))
        start=ors(base,present(W.Z))
        before=hyp(self.none(s,i))
        def good(p):
            first=give(present(suc(i)),i,next_gt(i),pair(p,before))
            return ors(first,self.none(s,suc(i)),False)
        def empty(p):
            lu=hyp(LT(u,suc(i)))
            prev=inst(before,u,hyp(LT(u,i)))
            eq=rw(flip(hyp(EQ(u,i))),lambda z:-self.eligible(s,z),p)
            miss=cases(use(at(D.last,u,i),lu),prev,eq)
            return ors(void(suc(i),miss),present(suc(i)))
        keep=get(hyp(present(i)),v,lambda lv,p:give(present(suc(i)),v,lt_trans(lv,next_gt(i)),p))
        step=cases(hyp(inv(i)),decide(self.eligible(s,i),good,empty),ors(keep,self.none(s,suc(i)),False))
        all0=induction(i,inv(i),start,step)
        full=at(all0,self.C.codes)
        available=inst(no,s,ls)
        out=cases(full,absurd(hyp(self.none(s,self.C.codes)),available,present(self.C.codes)),
                  hyp(present(self.C.codes)))
        return intro_all([(s,self.p)],out)

    def unique(self,a,b,A,B):
        def le(X,Y,u,v):
            x=inst(proj(X,1),v,hyp(LT(v,u)))
            return prove_by_contra(LT(v,u),proj(Y,0),x)
        return D.anti(le(A,B,a,b),le(B,A,b,a))

    def into(self,s,v,lv,pick,t,bit):
        return give(self.selected(t,s),v,lv,pair(pick,bit))

    def out(self,s,v,pick,t,seen):
        z=V(6207)
        def read0(_,both):
            chosen,hit=split(both)
            return rw(self.unique(z,v,chosen,pick),lambda x:self.bit(x,t),hit)
        return get(seen,z,read0)

    def roots_at(self,v):return add(add(add(self.o,self.n),self.p),mul(v,self.p))
    def agree_at(self,v,w):return add(self.roots_at(self.C.codes),mul(add(mul(v,self.C.codes),w),self.n))

    def active(self,v):
        s=V(6225)
        return Bex(s,self.p,self.root(v,s))

    def requirements(self):
        X=self.C.codes
        v,w=vs(6208,2)
        roots=new_labels(self.roots_at(v),self.d,self.p,lambda s:self.root(v,s))
        eq=new_labels(self.agree_at(v,w),self.cut,self.n,lambda t:matches(self.bit(v,t),self.bit(w,t)))
        return given([Ball(v,X,roots),Ball(v,X,Ball(w,X,chain(self.active(v),self.active(w),-EQ(v,w),eq)))])

    def fewer(self,j,lj,reps):
        v,i,z=vs(6210,3)
        def choose0(lv,chosen):
            li=hyp(LT(i,self.p))
            dup=hyp(self.duplicate(i,j))
            def common(_,data):
                pick_i,pick_j=split(data)
                eq=self.unique(z,v,pick_j,chosen)
                return rw(eq,lambda x:self.root(x,i),proj(proj(pick_i,0),1))
            same=get(dup,z,common)
            return self.repetition(reps,v,lv,i,li,dup,same,j)
        return get(inst(self.winners,j,lj),v,choose0)

    def repetition(self,reps,v,lv,i,li,dup,same,j):
        slots=use(many(reps,(v,lv),(i,li)),same)
        lab=intro_all([(i,self.p)],intro(dup.f,slots))
        return self.labels.bound(self.roots_at(v),self.d,le_le(self.small,self.lp),self.p,
                                 self.rep(j),self.repeats(j),lab)

    def agreement_bound(self,available,t,raw,agree,v,w,i,j):
        slots=use(inst(available,t,hyp(LT(t,self.n))),raw)
        lab=intro_all([(t,self.n)],intro(agree.f,slots))
        return self.labels.bound(self.agree_at(v,w),self.cut,self.lcut,self.n,
                                 self.same(i,j),self.equal(i,j),lab)

    def apart(self,i,j,li,lj,h,labels):
        v,w,t=vs(6213,3)
        def first(lv,A):
            def second(lw,B):
                eq=hyp(EQ(v,w))
                other=rw(flip(eq),lambda z:self.pick(j,z),B)
                clash=give(self.duplicate(i,j),v,lv,pair(A,other))
                diff=prove_by_contra(eq.f,clash,h)
                active0=give(self.active(v),i,li,proj(proj(A,0),1))
                active1=give(self.active(w),j,lj,proj(proj(B,0),1))
                available=apply(many(labels,(v,lv),(w,lw)),active0,active1,diff)
                agree=hyp(self.equal(i,j).pred(t))
                f,g=self.directions(t,i,j,agree)
                x=hyp(self.bit(v,t))
                y=hyp(self.bit(w,t))
                to1=self.out(j,w,B,t,use(f,self.into(i,v,lv,A,t,x)))
                to0=self.out(i,v,A,t,use(g,self.into(j,w,lw,B,t,y)))
                raw=pair(intro(x.f,to1),intro(y.f,to0))
                return self.agreement_bound(available,t,raw,agree,v,w,i,j)
            return get(inst(self.winners,j,lj),w,second)
        return get(inst(self.winners,i,li),v,first)

    def low_impossible(self):
        i,x,v,b,t=vs(6216,5)
        def at_poor(li,lx,data):
            score,poor=split(data)
            def selected(lv,pick):
                valid=proj(proj(pick,0),0)
                hit=hyp(self.bit(v,t))
                point=intro_all([(t,self.n)],intro(hit.f,self.into(i,v,lv,pick,t,hit)))
                start=self.raw(v),self.raw_col(v)
                end=self.score(i),self.column(i)
                le=compare_rows(self.C,self.n,start,end,point)
                # Discharge the poor-column assumption after opening its witnesses.
                def contradict(lb,body):
                    actual,large=split(body)
                    high=le_le(large,take(le,(b,lb,actual),(x,lx,score)))
                    return absurd(poor,high,EQ(W.Z,W.O))
                return get(valid,b,contradict)
            return get(inst(self.winners,i,li),v,selected)
        impossible=wrap_ex(hyp(self.bad()),[i,x],at_poor)
        return prove_by_contra(self.bad(),L(impossible,pa(6)),pa(15,W.O))

    def isolate(self):
        self.winners=self.least(hyp(-self.isolated()))
        stats('pointwise least competitor')
        labels=self.requirements()
        weak=apply(self.theorem(),*labels)
        no=self.low_impossible()
        return close([],labels,prove_by_contra(-self.isolated(),weak,no))


def prove(C):
    t=Isolate(C)
    return close([t.o,t.d,t.bias],[t.two,t.small,t.gap],pair(t.present,t.isolate()))


if __name__=='__main__':export(prove,*sys.argv[1:])
