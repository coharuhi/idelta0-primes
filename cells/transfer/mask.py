"""Choose a common mask directly, inserting one sample word at a time.
Per word the field and the two digits need not be enumerated in mask order.
Two pointwise comparisons to the canonical orders suffice.
"""
from digit_step import *
from labels import used,new_labels


class Initial:
    """Restrict the step rule of a counter to a shorter prefix."""
    def __init__(self,col,le):self.col,self.le,self.total=col,le,col.total
    def same(self,i,x,y):return self.col.same(i,x,y)
    def graph(self,i,x):return self.col.graph(i,x)
    def given(self,i,x):return self.col.given(i,x)
    def zero(self,A):return self.col.zero(A)
    def step(self,i,lt,*args):return self.col.step(i,lt_le(lt,self.le),*args)


class Mask(DigitStep):
    def __init__(self,C):
        self.early,self.late=W.Z,W.O
        C.offset=V(4800)
        super().__init__(C)
        self.lu=D.factor(C.high[2],self.P)
        self.lpos=product(product(C.high[3],self.positive),self.positive)
        C.height(pa(15,self.P),3)
        k,a,u=vs(4801,3)
        self.col=self.build('one mask',[k,a],self.lu,self.at_mask(k,a))
        self.grid=self.build('all masks',[k,u],self.ll,self.contents(k,u),1)
        self.tag0=suc(self.after)
        self.tag1=add(self.tag0,self.L)

    def contents(self,k,u):return CopyRows(self.C,lambda a:self.col(k,a),self.P,u)
    def address(self,k,u):return add(twice(u),k)
    def at_mask(self,k,a):return Indicator(self.C,lambda u:probe(self.C,self.address(k,u),a))

    def relabel(self,u):
        """One injection of hits at each side of the row comparison."""
        z=V(4804)
        def spec(tag,src,dst):
            slots=new_labels(tag,self.L,self.L,lambda i:probe(self.C,src,i))
            target=Ball(z,self.L,IF(used(tag,self.L,z),probe(self.C,dst,z)))
            return [slots,target]
        return given([*spec(self.tag0,self.address(self.early,u),self.before),
                      *spec(self.tag1,self.after,self.address(self.late,u))])

    def transport(self,tag,src,dst,slots,legal):
        proof=self.labels.cover(tag,self.L,self.ll,self.L,self.tests(src),self.observed(src),slots)
        occupied=self.labels.occ(tag,self.L)
        raw=self.labels.indicator(tag,self.L)
        def local(t,lt,done):
            def hit(p):
                q=use(inst(legal,t,lt),p)
                return done([raw.value(t,p),self.observed(dst).value(t,q)],pa(15,W.O))
            def miss(p):
                return self.observed(dst).pick(t,lambda A:done([raw.value(t,p),A],pa(5,A[0])))
            return decide(used(tag,self.L,t),hit,miss)
        smaller=linear(self.C,self.L,[Initial(occupied,self.ll),self.tests(dst)],lambda x,y:(x,y),local)
        a,b,v=vs(4810,3)
        X=self.tests(src).given(self.L,a)
        Y=self.tests(dst).given(self.L,b)
        def end(A):return le_le(take(proof,X,A),take(smaller,A,Y))
        return claim([X,Y],read([(occupied,self.L,v)],end))

    def word_witnesses(self):
        return [(self.C.offset,self.C.X),(self.M,suc(self.C.below()))]

    def per_word(self):
        u=V(4820)
        facts=[*self.requirements(),*self.links(),*self.relabel(u)]
        body=conj(*[f.f for f in facts])
        witnesses=some(self.word_witnesses(),body)
        return hyp(Ball(u,self.P,witnesses))

    def rate(self,u,lu,assumption):
        x,y,v,w=vs(4821,4)
        X=self.tests(self.address(self.early,u)).given(self.L,x)
        Y=self.tests(self.address(self.late,u)).given(self.L,y)
        def ready(_,lm,body):
            *conditions,slots0,legal0,slots1,legal1=split(body,10)
            small=D.from_succ(self.M,self.C.below(),lm)
            mid=apply(self.array_bound(),*conditions)
            low=self.transport(self.tag0,self.address(self.early,u),self.before,slots0,legal0)
            high=self.transport(self.tag1,self.after,self.address(self.late,u),slots1,legal1)
            stats('both mask orders')
            def combine0(A,B):
                start=P.scale(self.K,take(low,X,A))
                end=D.add_r(P.scale(self.K,take(high,B,Y)),twice(self.L))
                return le_le(start,le_le(take(mid,A,B),end))
            value=read([(self.tests(self.before),self.L,v),(self.tests(self.after),self.L,w)],combine0)
            return cut(small,value)
        witness=inst(assumption,u,lu)
        return claim([X,Y],wrap_ex(witness,[self.C.offset,self.M],ready))

    def horizontal(self,k,u,lu,cutoff=None):
        """The sum of column totals increases by the new row total."""
        def terms(x,y,d):return (y,add(x,d)) if k==self.early else (add(x,d),y)
        def local(a,la,done):
            col=self.col(k,a)
            def vals(A,B):
                def act(p):
                    inc=self.at_mask(k,a).value(u,p)
                    d=self.observed(self.address(k,u)).value(a,p)
                    e=col.step(u,lu,B,A,inc)
                    return done([A,B,d],same_le(e if k==self.early else flip(e)))
                return decide(probe(self.C,self.address(k,u),a),act,act)
            return read([(col,u,V(4830)),(col,suc(u),V(4831))],vals)
        cols=[self.grid(k,u),self.grid(k,suc(u)),self.tests(self.address(k,u))]
        if cutoff:
            le=check(LE(cutoff,self.L),self.q_small)
            cols=[Initial(c,le) for c in cols]
        return linear(self.C,cutoff or self.L,cols,terms,local)

    def combined(self,assumption):
        C,L,K=self.C,self.L,self.K
        u=V(4840)
        def terms(t,x,y):return mul(K,x),add(mul(K,y),twice(mul(t,L)))
        def first(xs):
            def local(a,la,done):
                col=self.col(self.early,a)
                return read([(col,W.Z,V(4848))],lambda A:done([A],same_le(col.zero(A))))
            base=linear(C,L,[self.grid(self.early,W.Z)],lambda x:(x,W.Z),local)
            x,y=xs
            return C.derive(*terms(W.Z,x[0],y[0]),P.scale(K,take(base,x)),pa(5,mul(K,y[0])))
        def advance(lu,prev,old,now):
            def ready(X,Y):
                inc=take(self.rate(u,lu,assumption),X,Y)
                low=take(self.horizontal(self.early,u,lu),old[0],now[0],X)
                high=take(self.horizontal(self.late,u,lu),old[1],now[1],Y)
                return C.derive(*terms(suc(u),now[0][0],now[1][0]),prev,inc,
                                P.scale(K,low),P.scale(K,high))
            return read([(self.tests(self.address(self.early,u)),L,V(4846)),
                         (self.tests(self.address(self.late,u)),L,V(4847))],ready)
        columns=lambda t:[(self.grid(k,t),L) for k in (self.early,self.late)]
        return fold(self.P,u,4841,columns,terms,first,advance)

    def select(self):
        """Every column bad would add at least one unit per mask."""
        a,x,y=vs(4850,3)
        C,U,L,K,B=self.C,self.P,self.L,self.K,self.C.B
        old=self.col(self.early,a).graph(U,x)
        new=self.col(self.late,a).graph(U,y)
        budget=lambda x,y:LE(mul(K,x),add(mul(K,y),twice(U)))
        target=some([(a,L),(x,B),(y,B)],conj(old,new,budget(x,y)))
        no=hyp(-target)
        assumption=self.per_word()
        total=self.combined(assumption)
        stats('row comparison across sample')
        def terms(t,u,v):
            return add(add(mul(K,v),twice(mul(t,U))),t),mul(K,u)
        def local(mask,lt,done):
            p,q=self.col(self.early,mask),self.col(self.late,mask)
            def ready(A,B1):
                u,bu,ou=A
                v,bv,ov=B1
                gate=hyp(budget(u,v))
                exhibit=put(target,[(mask,lt),(u,bu),(v,bv)],pack(ou,ov,gate))
                bad=prove_by_contra(gate.f,exhibit,no)
                le=C.adj(lt0(bad),*terms(W.O,u,v))
                return done([A,B1],le)
            return read([(p,U,V(4853)),(q,U,V(4854))],ready)
        m0,m1=self.grid(self.early,U),self.grid(self.late,U)
        allbad=affine(C,L,[m0,m1],terms,local)
        def contradiction(A,B1):
            fail=take(allbad,A,B1)
            ok=take(total,A,B1)
            stop=C.derive(L,W.Z,fail,ok)
            return prove_by_contra(no.f,self.lpos,stop)
        final=read([(m0,L,V(4855)),(m1,L,V(4856))],contradiction)
        return intro(assumption.f,final)


def prove(C):
    t=Mask(C)
    old=close([C.offset,t.M],[t.lm],t.laws[0])
    kept=[f for f in t.inputs if f is not t.lm]
    return close([t.K,t.N],kept,pack(old,t.laws[-2],t.select()))


if __name__=='__main__':export(prove,*sys.argv[1:])
