"""A new product factor from the checked selection and counting proofs."""
from leanless.smooth.station import *
from leanless.smooth.supply import aux_height
from leanless.smooth.rounds import log_conditions


class Step(Station):
    def contract(self,c,i,d,w,u,X,j):
        T,n,m,B=self.T,self.n,self.m,self.B
        r=suc(u)
        assert m==sample_size(u)
        self.station(c,i,d,w,r)
        U=self.U
        stats('station')
        A,y,q,t,K,N=vs(1460,6)
        h=aux_height(u)
        T0=Tape([h,A,X,y])
        g,guards,th=smooth(U,T0,q,h,t,u,K,N)
        th=cut(at(D.zgt,self.M),th)
        for proof in self.supplied:th=cut(proof,th)
        lj=hyp(g.log(n,j))
        self.logs=g.total,g.rules
        scaled=law(th,j,lj)
        box=[(A,X),(y,suc(A)),(q,A),(t,mul(A,X)),(K,suc(q)),(N,suc(q))]
        needed=hyp(some(box,conj(*[f.f for f in guards])))
        def got(*args):
            res=scaled
            for p in split(args[-1],len(guards)):res=cut(p,res)
            return res
        out=wrap_ex(needed,[A,y,q,t,K,N],got)
        self.j,self.X,self.u,self.r=j,X,u,r
        self.lj,self.needed,self.g=lj,needed,g
        self.choice=out
        stats('contract')
        return self


    def good(self,i,d,w):
        t=V(880)
        return AND(LT(W.Z,w),Bex(t,self.size,AND(self.valid(t,i,d),self.span(t,i,d,w))))

    def advance(self):
        c,i,d,w,r=self.parameters
        j,m,B,M=self.j,self.m,self.B,self.M
        Z,O=W.Z,W.O
        N=mul(m,d)
        v,t,s,k,e=vs(881,5)
        l,x,y,p,q=vs(860,5)
        lc,fit,pd,cap,valid,span=self.ports
        pw=hyp(LT(Z,w))
        width=mul(mul(twice(suc(j)),m),w)
        cost=self.g.cost(j)
        def output(v):
            return AND(self.good(suc(i),N,v),LE(mul(r,v),width))
        target=Bex(v,suc(M),output(v))
        pr=at(D.zgt,self.u)
        # One unit of positive width may always be spent.
        rm=right(pa(12,twice(mul(r,r)),r),D.factor(twice_pos(product(pr,pr)),r))
        mw=right(pa(12,w,m),D.factor(pw,m))
        room=le_le(rm,le_le(mw,right(flip(pa(11,twice(suc(j)),m,w)),D.factor(twice_pos(at(D.zgt,j)),mul(m,w)))))
        raised=right(combine(pa(14,suc(j),mul(m,w),mul(m,w)),flip(distribute_right(suc(j),suc(j),mul(m,w))),flip(pa(11,twice(suc(j)),m,w))),
            left(pa(12,twice(mul(m,w)),j),right(pa(12,twice(mul(m,w)),suc(j)),
                   D.times_l(twice_pos(product(self.pm,pw)),weak_lt(at(D.gt,j))))))
        high=le_lt(cap,self.limitB)
        short=le_lt(D.factor(self.pm,d),high)
        def chosen(ls,aligned):
            def extend(lt,extension):
                next0=law(self.future,c,i,d,s,t,lc,ls,lt,fit,pd,short,high,proj(extension,0),valid)
                rows=[(l,count_labels(self.n)),(x,self.n),(y,self.n),(p,B),(q,B)]
                ll,lx,ly,lp,lq=given([LT(a,b) for a,b in rows])
                a,b=given([self.done(t,suc(i),N,l,x,p),self.done(t,suc(i),N,l,y,q)])
                def rewrite(x,p,hold):
                    change=rw(pa(12,m,d),lambda r:self.graph([t,suc(i),N,l,x],r,p),hold)
                    return give(self.column(c,i,d,s,l,x,m,p),t,lt,pair(extension,change))
                bound=law(aligned,l,ll,x,lx,y,ly,p,lp,q,lq,rewrite(x,p,a),rewrite(y,q,b))
                def done(k,lk,pk,small,diff):
                    final=intro_all(rows,close([],[a,b],diff))
                    state=self.good(suc(i),N,k)
                    chosen=-W.expr[-state][2]
                    good=pair(pk,give(chosen,t,lt,pair(next0,final)))
                    return give(target,k,under(lk),pair(good,small))
                def div(_,le,eq):
                    low,up=D.under(r,width,pr,k,e,le,eq)
                    pk=prove_by_contra(LE(k,Z),up,le_le(
                          right(combine(lift(eq0(O),lambda j:mul(r,j)),pa(10,r)),D.times_l(pr,D.add_r(hyp(LE(k,Z)),O))),room))
                    def under0(lk):
                        top=le_lt(bound,D.add_l(mul(r,q),le_lt(raised,up)))
                        eq=self.norm(add(mul(r,q),mul(r,suc(k))),mul(r,suc(add(k,q))))
                        bad=LT(add(k,q),p)
                        diff=prove_by_contra(bad,H(eq,top),D.times_l(pr,lt0(hyp(bad))))
                        return done(k,lk,pk,low,diff)
                    def over(lk):
                        pm=lt_le(product(self.pm,pd),cap)
                        limit=le_le(D.times_l(pr,weak_lt(lk)),low)
                        at_m=self.cap([t,suc(i),N,l,x],N,cap,lp,a)
                        return done(M,pa(15,M),pm,limit,le_le(at_m,le_le(cap,D.in_sum(M,q))))
                    return decide(LE(k,M),under0,over)
                return wrap_ex(law(D.div,r,pr,width),[k,e],div)
            return get(law(self.available,c,s,i,lc,ls,fit),t,extend)
        self.factor=get(self.choice,s,chosen)
        self.pw=pw
        self.income=width
        return self


def test(depth):
    raw=build_count('step',depth)
    T=Tape(vs(650,4))
    n,u,M,X,j=vs(654,5)
    m=sample_size(u)
    c,i,d,w=vs(875,4)
    S=make(T,n,m,M,raw,depth,Step).contract(c,i,d,w,u,X,j).advance()
    hs=[*T.assumptions,*S.conditions,S.dy,*S.logs,S.lj,*S.ports,S.needed,S.pw]
    finish(close([*T.pars,n,u,M,X,j,c,i,d,w],hs,S.factor))


if __name__=='__main__':test(int(sys.argv[1]))
