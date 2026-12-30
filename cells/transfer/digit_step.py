"""From incidences to the two arrays of binary digit tests in Section 3."""
from packing import *
from threshold import test,actual,digits


class DigitStep(Packing):
    def __init__(self,C):
        super().__init__(C)
        self.L=mul(self.S,self.q)
        high=mul_le(self.inputs[1],self.inputs[1])
        self.ll=C.adj(P.scale(self.P,mul_le(high,high)),self.L,C.below())
        self.before=add(self.child_space(self.q),mul(sq(self.M),self.S))
        self.after=suc(self.before)
        k=V(4720)
        self.tests=self.build('digit tests',[k],self.ll,self.observed(k))

    def observed(self,k):return Indicator(self.C,lambda i:probe(self.C,k,i))

    def digit_pred(self,post,i):return R(self.after if post else self.before,i)
    def digit_count(self,post):return self.tests(self.after if post else self.before)
    def digit_bit(self,post):return Indicator(self.C,lambda i:self.digit_pred(post,i))

    def old_index(self,b,t):return mul(add(mul(b,self.q),t),self.q)

    def old_base(self,b):return prod(b,self.q,self.q)

    def links(self):
        b,t,a,d=vs(4721,4)
        q,K,M=self.q,self.K,self.M
        before=self.digit_pred(False,add(self.old_index(b,t),d))
        after=self.digit_pred(True,add(mul(t,q),d))
        good=test(K,a,d)
        old=schema([self.child(t).given(M,a)],Ball(d,q,IF(before,good)))
        new=schema([self.row(t).given(M,a)],Ball(d,q,IF(good,after)))
        return given([Ball(b,self.P,Ball(t,q,old)),Ball(t,self.S,new)])

    def child_block(self,b,lb,A,Y,link):
        """For fixed field pair b, the child array gains at most V."""
        t=V(4730)
        C,q,M=self.C,self.q,self.M
        obs=self.digit_count(False)
        base=self.old_base(b)
        def terms(i,x,y):return x,add(A[0],y)
        def first(xs):
            X,V0=xs
            left0=obs.same(base,move_index(obs,C.norm(self.old_index(b,W.Z),base),X),A)
            right0=trans(lift(self.childpay.zero(V0),lambda z:add(A[0],z)),pa(1,A[0]))
            return same_le(trans(left0,flip(right0)))
        def advance(lt,prev,old,now):
            start=self.old_index(b,t)
            end=add(start,q)
            more=D.discard(b,self.P,lb)
            top=C.adj(P.scale(q,P.scale(q,more)),self.old_base(suc(b)),self.L)
            mid=C.adj(P.scale(q,D.discard(t,q,lt)),mul(suc(t),q),sq(q))
            within=C.adj(D.plus_l(base,mid),end,self.old_base(suc(b)))
            bound=le_le(within,top)
            y=move_index(obs,C.norm(self.old_index(b,suc(t)),end),now[0])
            def ready(B):
                align=take(many(link,(b,lb),(t,lt)),B)
                def pay(U):
                    cmp=digits(C,self.pay,obs,self.digit_bit(False),self.L,start,bound,
                               old[0],y,B[0],U,True,lambda d,ld:inst(align,d,ld))
                    inc=RowReward(C,self.child,self.pay,M).value(t,B,U)
                    e=self.childpay.step(t,lt,now[1],old[1],inc)
                    return C.derive(*terms(suc(t),now[0][0],now[1][0]),prev,cmp,same_le(flip(e)))
                return actual(C,self.pay,B[0],V(4736),pay)
            return read([(self.child(t),M,V(4735))],ready)
        columns=lambda u:[(obs,self.old_index(b,u)),(self.childpay,u)]
        result=fold(q,t,4731,columns,terms,first,advance)
        v=self.childpay.given(q,V(4737))
        y=move_index(obs,C.norm(self.old_base(suc(b)),self.old_index(b,q)),Y)
        return claim([v],take(result,y,v))

    def old_count(self,link,Vpay):
        b=V(4740)
        C,q,v=self.C,self.q,Vpay[0]
        obs=self.digit_count(False)
        def terms(u,x):return x,mul(u,v)
        def first(xs):
            e=obs.zero(move_index(obs,C.norm(self.old_base(W.Z),W.Z),xs[0]))
            return same_le(trans(e,flip(mul0(v))))
        def advance(lb,prev,old,now):
            block=take(self.child_block(b,lb,old[0],now[0],link),Vpay)
            return C.derive(*terms(suc(b),now[0][0]),prev,block)
        return fold(self.P,b,4741,lambda u:[(obs,self.old_base(u))],terms,first,advance)

    def new_count(self,link):
        s=V(4750)
        C,q,M=self.C,self.q,self.M
        obs=self.digit_count(True)
        score=self.score(M)
        def first(xs):
            A,B=xs
            e=obs.zero(move_index(obs,mul0(q),B))
            return same_le(trans(score.zero(A),flip(e)))
        def advance(ls,prev,old,now):
            start=mul(s,q)
            end=add(start,q)
            bound=C.adj(P.scale(q,D.discard(s,self.S,ls)),end,self.L)
            y=move_index(obs,C.norm(mul(suc(s),q),end),now[1])
            def ready(B):
                align=take(inst(link,s,ls),B)
                def pay(U):
                    cmp=digits(C,self.pay,obs,self.digit_bit(True),self.L,start,bound,
                               old[1],y,B[0],U,False,lambda d,ld:inst(align,d,ld))
                    inc=self.reward(M).value(s,B,U)
                    e=score.step(s,ls,now[0],old[0],inc)
                    return C.derive(now[0][0],now[1][0],prev,cmp,same_le(e))
                return actual(C,self.pay,B[0],V(4756),pay)
            return read([(self.row(s),M,V(4755))],ready)
        cols=lambda x:[(score,x),(obs,mul(x,q))]
        return fold(self.S,s,4751,cols,lambda u,x,y:(x,y),first,advance)

    def array_bound(self):
        C,K,L=self.C,self.K,self.L
        old,new=self.links()
        conditions=self.requirements()
        estimate=apply(self.theorem(),*conditions)
        parent=self.new_count(new)
        stats('parent digits')
        x,y,v,w=vs(4760,4)
        X=self.digit_count(False).given(L,x)
        Y=self.digit_count(True).given(L,y)
        def ready(Vpay,Wpay):
            lower=take(self.old_count(old,Vpay),X)
            upper=take(parent,Wpay,Y)
            mid=take(estimate,Vpay,Wpay)
            final=P.scale(K,le_le(lower,le_le(mid,D.add_r(upper,twice(prod(self.P,self.q,K))))))
            return C.adj(final,mul(K,x),add(mul(K,y),twice(L)))
        get_scores=read([(self.childpay,self.q,v),(self.score(self.M),self.S,w)],ready)
        stats('child digits')
        return close([],[*conditions,old,new],claim([X,Y],get_scores))


def prove(C):
    t=DigitStep(C)
    return close([t.K,t.M,t.N],t.inputs,pack(t.laws[0],t.laws[-1],t.array_bound()))


if __name__=='__main__':export(prove,*sys.argv[1:])
