"""Final mask from a pointwise upper bound on the quotient labels."""
from mask import *
from labels import fresh


def four0(t):return twice(twice(t))
def sixteen(t):return four0(four0(t))
def three(t):return add(twice(t),t)


class End(Mask):
    def __init__(self,C):
        super().__init__(C)
        self.A=V(4860)
        self.ratio=hyp(LE(four0(self.A),three(self.K)))
        self.q_small=D.factor(product(C.high[3],self.positive),self.q)

    def range_bound(self):
        big=self.C.derive(four0(self.A),four0(self.K),self.ratio,pa(5,self.K))
        n=four0(W.O)
        pos=twice_pos(twice_pos(pa(6)))
        return cancel_times(pos,self.C.adj(big,mul(n,self.A),mul(n,self.K)))

    def final_condition(self,k):
        u,off,d,r,l,v,s=vs(4861,7)
        K,q,A=self.K,self.q,self.A
        # The survivors have at least K-r different final quotient labels.
        slots=Ball(s,l,fresh(v,A,s))
        good=some([(r,K),(l,suc(K)),(v,self.C.X)],
                  conj(LE(sq(r),d),LE(K,add(l,r)),slots))
        flags=new_labels(off,q,q,lambda a:probe(self.C,self.address(k,u),a))
        allowed=Ball(d,q,IF(used(off,q,d),good))
        return hyp(Ball(u,self.P,Bex(off,self.C.X,AND(flags,allowed))))

    def terminal_test(self,good,d):
        r,l,v=vs(4870,3)
        def witness(lr,_,__,data):
            small,enough,slots=split(data,3)
            lk=le_le(D.factor(self.inputs[0],self.K),self.lq)
            la=le_le(self.range_bound(),lk)
            estimate=self.labels.inject(v,self.A,la,l,slots)
            size=le_le(enough,D.add_r(estimate,r))
            return give(test(self.K,self.A,d),r,lr,pair(small,size))
        return wrap_ex(good,[r,l,v],witness)

    def score_bound(self,U):
        """4A<=3K gives 16 reward(A) + q <= 16q."""
        A,K,C=self.A,self.K,self.C
        le=self.range_bound()
        e=self.pay.low(A,U,le)
        def gap(z,eq):
            # K=A+z. Bound K^2 by 16z^2 and use reward(A)+z^2=K^2.
            bound=C.derive(K,four0(z),self.ratio,
                           *([same_le(flip(eq))]*4))
            price=mul_le(bound,bound)
            x=U[0]
            moved=rw(flip(eq),lambda y:EQ(add(x,sq(A)),twice(mul(y,A))),e)
            near=C.derive(add(x,sq(z)),sq(add(A,z)),same_le(moved))
            full=right(lift(eq,sq),near)
            return C.derive(add(sixteen(x),self.q),sixteen(self.q),P.scale(sixteen(W.O),full),price)
        return difference(le,V(4874),gap)

    def final_word(self,k,u,lu,all_words):
        C,q=self.C,self.q
        off,x,y,v=vs(4875,4)
        src=self.address(k,u)
        row=Initial(self.tests(src),self.q_small)
        X=row.given(q,x)
        def witness(_,data):
            label,legal=split(data)
            cover=self.labels.cover(off,q,self.lq,q,row,self.observed(src),label)
            occ=Initial(self.labels.occ(off,q),self.lq)
            ind=self.labels.indicator(off,q)
            def ready(A,Y):
                def link(d,ld):
                    premise=ind.pred(add(W.Z,d))
                    hit=rw(eq0(d),ind.pred,hyp(premise))
                    good=use(inst(legal,d,ld),hit)
                    return intro(premise,self.terminal_test(good,d))
                def with_price(U):
                    end=move_index(occ,flip(eq0(q)),Y)
                    reached=digits(C,self.pay,occ,ind,q,W.Z,same_le(eq0(q)),A,end,
                                   self.A,U,True,link)
                    zero=occ.zero(A)
                    le=le_le(take(cover,X,Y),reached)
                    bound=C.derive(x,U[0],le,same_le(zero))
                    return C.derive(add(sixteen(x),q),sixteen(q),
                                    P.scale(sixteen(W.O),bound),self.score_bound(U))
                return actual(C,self.pay,self.A,V(4879),with_price)
            return read([(occ,W.Z,v),(occ,q,y)],ready)
        return claim([X],get(inst(all_words,u,lu),off,witness))

    def terminal_mass(self,k,all_words):
        C,q=self.C,self.q
        u=V(4880)
        def terms(t,x):return add(sixteen(x),mul(q,t)),sixteen(mul(q,t))
        def first(xs):
            def local(a,la,done):
                col=self.col(k,a)
                return read([(col,W.Z,V(4883))],lambda A:done([A],same_le(col.zero(A))))
            base=linear(C,q,[Initial(self.grid(k,W.Z),self.q_small)],lambda x:(x,W.Z),local)
            return C.adj(P.scale(sixteen(W.O),take(base,*xs)),*terms(W.Z,xs[0][0]))
        def advance(lu,prev,old,now):
            def ready(X):
                high=take(self.final_word(k,u,lu,all_words),X)
                up=take(self.horizontal(k,u,lu,q),old[0],now[0],X)
                return C.derive(*terms(suc(u),now[0][0]),prev,high,P.scale(sixteen(W.O),up))
            return read([(self.tests(self.address(k,u)),q,V(4884))],ready)
        assert k==self.early
        return fold(self.P,u,4881,lambda t:[(self.grid(k,t),q)],terms,first,advance)

    def last_mask(self):
        k=self.early
        C,U,q,B=self.C,self.P,self.q,self.C.B
        a,x=vs(4890,2)
        def ok(v):return LE(add(sixteen(v),U),sixteen(U))
        target=some([(a,q),(x,B)],AND(self.col(k,a).graph(U,x),ok(x)))
        no=hyp(-target)
        assumption=self.final_condition(k)
        total=self.terminal_mass(k,assumption)
        stats('final quotient labels')
        def terms(t,x):return add(sixteen(mul(U,t)),t),add(sixteen(x),mul(U,t))
        def local(mask,lt,done):
            def ready(A):
                y,b,g=A
                gate=hyp(ok(y))
                exhibit=put(target,[(mask,lt),(y,b)],pair(g,gate))
                bad=prove_by_contra(gate.f,exhibit,no)
                return done([A],C.adj(lt0(bad),*terms(W.O,y)))
            return read([(self.col(k,mask),U,V(4892))],ready)
        col=self.grid(k,U)
        allbad=affine(C,q,[Initial(col,self.q_small)],terms,local)
        def contradiction(A):
            le=C.derive(q,W.Z,take(allbad,A),take(total,A))
            return prove_by_contra(no.f,self.positive,le)
        final=read([(col,q,V(4893))],contradiction)
        return intro(assumption.f,final)


def prove(C):
    t=End(C)
    return close([t.K,t.A],[*t.inputs[:2],t.ratio],pair(t.laws[-2],t.last_mask()))


if __name__=='__main__':export(prove,*sys.argv[1:])
