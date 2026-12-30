"""Unmasked induction. A family of local merge witnesses and endpoint
labels forces a large change on a single tick. No list of masks, games,
or assumed laws of counters in the final induction.
"""
from endpoint import *


class Drift(End):
    def __init__(self,C):
        super().__init__(C)
        self.early,self.late=vs(4900,2)
        self.J,self.w,self.E=vs(4902,3)
        self.cost=hyp(LE(twice(prod(self.w,self.K,self.E)),self.P))
        self.room=hyp(LT(sixteen(suc(three(self.J))),self.K))

    def address(self,k,u):return add(mul(k,self.P),u)

    def slot(self,j,t,post=False):
        bank=suc(twice(j)) if post else twice(j)
        return add(mul(bank,suc(self.w)),t)

    def start(self,j):return self.slot(j,W.Z)

    def unmasked(self,j):return self.col(self.start(j),W.Z)

    def at0(self,j,u):return probe(self.C,self.address(self.start(j),u),W.Z)

    def assumptions(self):
        j,u,a=vs(4905,3)
        P,L,J=self.P,self.L,self.J
        def at_side(post):return probe(self.C,self.address(self.slot(j,W.Z,post),u),a)
        start=Ball(u,P,self.at0(W.Z,u))
        left0=Ball(j,suc(J),Ball(a,L,Ball(u,P,IF(self.at0(j,u),at_side(False)))))
        right0=Ball(j,J,Ball(a,L,Ball(u,P,IF(at_side(True),self.at0(suc(j),u)))))
        words=W.sub(W.sub(self.per_word().f,self.early,self.slot(j,self.w)),self.late,self.slot(j,self.w,True))
        finish=self.final_condition(self.slot(J,self.w))
        return [*given([start,left0,right0,Ball(j,J,words)]),finish]

    def violation(self):
        j,t,a,x,y=vs(4910,5)
        def side(post):
            s,r=self.slot(j,t,post),self.slot(j,suc(t),post)
            if post:s,r=r,s
            payload=conj(self.col(s,a).graph(self.P,x),self.col(r,a).graph(self.P,y),
                         LT(add(y,self.E),x))
            return some([(j,self.J if post else suc(self.J)),(t,self.w),(a,self.L),
                         (x,self.C.B),(y,self.C.B)],payload)
        return OR(side(False),side(True))

    def start_count(self,start):
        col=self.unmasked(W.Z)
        k=self.start(W.Z)
        t=V(4915)
        def base(xs):return same_le(flip(col.zero(xs[0])))
        def advance(lt,prev,old,now):
            hit=self.at_mask(k,W.Z).value(t,inst(start,t,lt))
            update=col.step(t,lt,now[0],old[0],hit)
            return right(flip(update),D.add_r(prev,W.O))
        return fold(self.P,t,4916,lambda u:[(col,u)],lambda u,x:(u,x),base,advance)

    def match(self,post,j,lj,a,la,side):
        """Compare a trial mask at tick zero with the unmasked count."""
        C=self.C
        k=self.slot(j,W.Z,post)
        canonical=self.start(suc(j) if post else j)
        keys=[(k,a),(canonical,W.Z)]
        if not post:keys.reverse()
        (l,v),(r,w)=keys
        def local(u,lu,done):
            edge=many(side,(j,lj),(a,la),(u,lu))
            f=self.at_mask(l,v)
            g=self.at_mask(r,w)
            def yes(hit):return done([f.value(u,hit),g.value(u,use(edge,hit))],pa(15,W.O))
            def no(miss):return g.pick(u,lambda B:done([f.value(u,miss),B],pa(5,B[0])))
            return decide(f.pred(u),yes,no)
        return linear(C,self.P,[self.col(l,v),self.col(r,w)],lambda x,y:(x,y),local)

    def sweep(self,post,j,lj,a,la,side,U,no):
        """If no tick witnesses the conclusion, w ticks cost at most w E."""
        t=V(4920)
        C,E=self.C,self.E
        def bank(s):return self.col(self.slot(j,s,post),a)
        def terms(s,v):
            x,y=(v,U[0]) if post else (U[0],v)
            return x,add(y,mul(s,E))
        def base(xs):
            compare=self.match(post,j,lj,a,la,side)
            le=take(compare,xs[0],U) if post else take(compare,U,xs[0])
            return C.adj(le,*terms(W.Z,xs[0][0]))
        def advance(lt,prev,old,now):
            A,B=(now[0],old[0]) if post else (old[0],now[0])
            x,bx,gx=A
            y,by,gy=B
            bad=hyp(LT(add(y,E),x))
            pick=W.expr[-no.f][2 if post else 1]
            data=put(pick,[(j,lj),(t,lt),(a,la),(x,bx),(y,by)],pack(gx,gy,bad))
            other=W.expr[-no.f][1 if post else 2]
            flag=ors(data,other,not post)
            change=prove_by_contra(bad.f,flag,no)
            return C.derive(*terms(suc(t),now[0][0]),prev,change)
        return fold(self.w,t,4921,lambda s:[(bank(s),self.P)],terms,base,advance)

    def propagate(self,assumptions,no,common):
        start,left0,right0,word,_=assumptions
        j,a,x,y=vs(4930,4)
        C,K,n,w=self.C,self.K,self.P,self.w
        def terms(i,v):
            return mul(K,n),add(mul(K,v),prod(three(i),n))
        def base(xs):
            return C.adj(P.scale(K,take(self.start_count(start),xs[0])),*terms(W.Z,xs[0][0]))
        def advance(lj,prev,old,now):
            pre=self.slot(j,w)
            post=self.slot(j,w,True)
            choice=use(at(common,pre,post),inst(word,j,lj))
            def ready(la,lx,ly,body):
                A,B,est=split(body,3)
                fwd=self.sweep(False,j,lt_trans(lj,next_gt(self.J)),a,la,left0,old[0],no)
                bwd=self.sweep(True,j,lj,a,la,right0,now[0],no)
                charge0=P.scale(K,take(fwd,(x,lx,A)))
                charge1=P.scale(K,take(bwd,(y,ly,B)))
                return C.derive(*terms(suc(j),now[0][0]),prev,charge0,charge1,est,self.cost)
            return wrap_ex(choice,[a,x,y],ready)
        return fold(self.J,j,4934,lambda i:[(self.unmasked(i),n)],terms,base,advance)

    def force(self):
        common=gens([self.early,self.late],self.select())
        last=gen(self.early,self.last_mask())
        facts=self.assumptions()
        goal=self.violation()
        no=hyp(-goal)
        stage=self.propagate(facts,no,common)
        stats('unmasked stage induction')
        a,x,z=vs(4940,3)
        C,n,K,J=self.C,self.P,self.K,self.J
        terminal=use(at(last,self.slot(J,self.w)),facts[-1])
        def choice(la,bx,body):
            final,small=split(body)
            def at_end(Z0):
                large=take(stage,Z0)
                drift=self.sweep(False,J,next_gt(J),a,lt_le(la,self.q_small),facts[1],Z0,no)
                step=P.scale(K,take(drift,(x,bx,final)))
                spare=prod(self.w,K,self.E)
                budget=C.derive(spare,n,self.cost,pa(5,spare))
                # 16 x + n <= 16 n.  Pass back through the last shift.
                forward=C.derive(mul(K,n),add(mul(K,x),mul(suc(three(J)),n)),large,step,budget)
                loss=C.derive(mul(n,K),mul(n,sixteen(suc(three(J)))),
                              P.scale(sixteen(W.O),forward),P.scale(K,small))
                return prove_by_contra(no.f,D.mul_l(C.high[3],self.room),loss)
            return read([(self.unmasked(J),n,z)],at_end)
        return close([],facts,wrap_ex(terminal,[a,x],choice))

    def numerical(self):
        return [*[f for f in self.inputs if f is not self.lm],self.ratio,self.cost,self.room]

    def parameters(self):return [self.K,self.N,self.A,self.J,self.w,self.E]


def prove(C):
    t=Drift(C)
    rows=close([C.offset,t.M],[t.lm],t.laws[0])
    out=pack(rows,t.laws[-2],t.force())
    return close(t.parameters(),t.numerical(),out)


if __name__=='__main__':export(prove,*sys.argv[1:])
