"""An invariant indexed by the stage and by the actual sample size.
Composition doubles the number of stages and squares three coefficients.
"""
from leanless.smooth.step import *
from leanless.scale import doublings
from leanless.decay import combine_powers
from leanless.jump import exchange


def positive_power(pm,n):
    for _ in range(n):pm=product(pm,pm)
    return pm


class Iterate(Step):
    def initial_state(self):
        Z,O=W.Z,W.O
        c=V(875)
        pM=hyp(LT(Z,self.M))
        first=self.good(Z,O,O)
        def initial(lc,_):
            l,x,y,p,q=vs(860,5)
            row=c,Z,O,l,x
            args=[(l,count_labels(self.n)),(x,self.n),(y,self.n),(p,self.B),(q,self.B)]
            lp=hyp(LT(p,self.B))
            a=hyp(self.done(*row,p))
            b=hyp(self.done(c,Z,O,l,y,q))
            small=self.cap(row,O,one_le(pM),lp,a)
            enough=le_le(small,D.in_sum(O,q))
            span=intro_all(args,close([],[a,b],enough))
            return pair(pa(6),give(-W.expr[-first][2],c,lc,pair(at(self.init,c),span)))
        self.initial=close([],[pM],get(self.T.first(self.T.width),c,initial))
        return self

    def once(self):
        c,i,d,w,r=self.parameters
        m,M=self.m,self.M
        Z,O=W.Z,W.O
        K=self.K=doublings(O,16)
        self.capacity=hyp(LE(mul(m,K),self.T.h))
        self.stock=hyp(Ball(w,suc(M),IF(LT(Z,w),self.needed.f)))
        small,positive,enough,lo,good=hs=given([LE(suc(i),K),LT(Z,d),LE(mul(m,d),M),
                                                        LT(w,suc(M)),self.good(i,d,w)])
        pw,code=split(good)
        budget=le_le(D.times_l(self.pm,small),self.capacity)
        def reach(lc,hit):
            valid,span=split(hit)
            formula=self.factor
            for h in [lc,budget,valid,span,pw,law(self.stock,w,lo,pw)]:formula=cut(h,formula)
            return formula
        self.one=close([i,d,w],hs,get(code,c,reach))
        return self

    def repeat(self,precision):
        M,K,m=self.M,self.K,self.m
        j,r=self.j,self.r
        Z,O=W.Z,W.O
        t=twice(suc(j))
        cost=mul(t,m)
        k,q,ratio,price=O,m,r,cost
        i,d,w,v,y=vs(895,5)
        step=self.one
        pq=self.pm
        for index in range(16):
            mid=add(i,k)
            total=add(i,twice(k))
            next_size=mul(q,d)
            q2=mul(q,q)
            next2=mul(q2,d)
            fin,pd,cap,lw,prev=hs=given([LE(total,K),LT(Z,d),LE(next2,M),LT(w,suc(M)),self.good(i,d,w)])
            range2=left(flip(pa(2,i,k,k)),fin)
            range1=le_le(D.in_sum(mid,k),range2)
            cap2=left(pa(11,q,q,d),cap)
            cap1=le_le(D.factor(pq,next_size),cap2)
            first=law(step,i,d,w,range1,pd,cap1,lw,prev)
            goal=Bex(V(881),suc(M),AND(self.good(total,next2,V(881)),LE(
                                    mul(mul(ratio,ratio),V(881)),mul(mul(price,price),w))))
            def halfway(ly,h):
                a0,b0=split(h)
                def end(lv,p):
                    a1,b1=split(p)
                    up=left(flip(pa(11,ratio,ratio,v)),P.scale(ratio,b1))
                    down=right(flip(pa(11,price,price,w)),P.scale(price,b0))
                    paid=le_le(right(exchange(ratio,price,y),up),down)
                    size=rw(flip(pa(11,q,q,d)),lambda z:self.good(add(mid,k),z,v),a1)
                    actual=rw(pa(2,i,k,k),lambda z:self.good(z,next2,v),size)
                    return give(goal,v,lv,pair(actual,paid))
                return get(law(step,mid,next_size,y,range2,product(pq,pd),cap2,ly,a0),v,end)
            step=close([i,d,w],hs,get(first,y,halfway))
            k,q,ratio,price=twice(k),q2,mul(ratio,ratio),mul(price,price)
            pq=product(pq,pq)
        assert k==K
        full=hyp(EQ(M,q))
        profit=hyp(LT(mul(precision,squares(t,16)),ratio))
        pm=H(flip(full),pq)
        top=trans(pa(10,q),flip(full))
        out=law(step,Z,O,O,same_le(eq0(K)),pa(6),same_le(top),under(one_le(pm)),use(self.initial,pm))
        expansion=combine_powers(t,m,refl(cost),16)
        target=Bex(v,suc(M),AND(self.good(K,M,v),LT(mul(precision,v),M)))
        def got(lv,h):
            g,b=split(h)
            ready=rw(eq0(K),lambda k:self.good(k,mul(q,O),v),g)
            state=rw(top,lambda n:self.good(K,n,v),ready)
            low=right(flip(expansion),right(pa(10,price),b))
            scaled=left(exchange(precision,ratio,v),right(flip(pa(11,precision,squares(t,16),q)),P.scale(precision,low)))
            strict=H(lift(flip(full),lambda z:mul(ratio,z)),le_lt(scaled,D.mul_lt(profit,pq)))
            bad=LE(M,mul(precision,v))
            small=prove_by_contra(bad,strict,P.scale(ratio,hyp(bad)))
            return give(target,v,lv,pair(state,small))
        self.full,self.profit=full,profit
        self.final=get(out,v,got)
        self.precision=precision
        stats('iterated')
        return self


def iteration(depth,name,cls=Iterate):
    raw=build_count(name,depth)
    T=Tape(vs(650,4))
    n,u,M,X,j,C=vs(654,6)
    m=sample_size(u)
    c,i,d,w=vs(875,4)
    S=make(T,n,m,M,raw,depth,cls).contract(c,i,d,w,u,X,j).advance()
    S.initial_state().once().repeat(C)
    S.inputs=[*T.pars,n,u,M,X,j,C]
    S.hypotheses=[*T.assumptions,*S.conditions,S.dy,*S.logs,S.lj,S.capacity,S.stock,S.full,S.profit]
    return S


def test(depth):
    S=iteration(depth,'iterate')
    finish(close(S.inputs,S.hypotheses,S.final))


if __name__=='__main__':test(int(sys.argv[1]))
