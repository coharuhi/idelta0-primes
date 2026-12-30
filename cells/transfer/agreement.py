"""The agreement estimate of Section 7 for a binary correctness matrix.
All counts, including those of repeated entries, are constructed here.
"""
from children import *
from labels import Labels,new_labels,upper


class ProductRows:
    def __init__(self,C,row,p,i):
        self.C,self.row,self.p,self.i=C,row,p,i
        self.cap=sq(p)
        self.fit=C.small(self.cap)

    def graph(self,t,v):
        x,y=vs(6105,2)
        col=self.row(t)
        return some([(x,self.C.B),(y,self.C.B)],
                    conj(col.graph(self.p,x),col.graph(self.i,y),EQ(v,mul(x,y))))

    def small(self,t,A,D0):
        col=self.row(t)
        def bound(z,B):return right(pa(10,self.p),col.bound_at(z,B))
        return mul_le(bound(self.p,A),bound(self.i,D0))

    def value(self,t,A,D0):
        x,b,g=A
        y,c,h=D0
        z=mul(x,y)
        pr=put(self.graph(t,z),[(x,b),(y,c)],pack(g,h,refl(z)))
        return z,le_lt(self.small(t,A,D0),self.fit),pr

    def pick(self,t,fn):
        return read([(self.row(t),self.p,V(6110)),(self.row(t),self.i,V(6111))],
                    lambda A,B:fn(self.value(t,A,B)))

    def unpacked(self,t,A,offset,fn):
        x,y=vs(offset,2)
        def get0(lx,ly,body):
            g,h,e=split(body,3)
            return fn((x,lx,g),(y,ly,h),e)
        return wrap_ex(A[2],[x,y],get0)

    def bound(self,t,A):
        return self.unpacked(t,A,6110,lambda X,Y,e:left(flip(e),self.small(t,X,Y)))

    def same(self,t,A,B):
        col=self.row(t)
        def got(X,Y,e):
            def both(U,V0,f):
                i=col.same(self.p,X,U)
                j=col.same(self.i,Y,V0)
                return combine(e,lift(i,lambda a:mul(a,Y[0])),lift(j,lambda b:mul(U[0],b)),flip(f))
            return self.unpacked(t,B,6112,both)
        return self.unpacked(t,A,6110,got)


def matches(f,g):return AND(IF(f,g),IF(g,f))


def matching(f,g,p,q):
    if p.f==f and q.f==g:return pair(intro(f,q),intro(g,p))
    if p.f==-f and q.f==-g:
        return pair(intro(f,absurd(hyp(f),p,g)),intro(g,absurd(hyp(g),q,f)))
    agree=matches(f,g)
    if p.f==f:return prove_by_contra(agree,use(proj(hyp(agree),0),p),q)
    return prove_by_contra(agree,use(proj(hyp(agree),1),q),p)


class Agreement:
    def __init__(self,C):
        self.C=C
        C.offset,self.d,self.bias,i,j=vs(6100,5)
        self.o=C.offset
        self.p=sq(sq(C.H))
        self.P=sq(self.p)
        self.n=twice(self.P)
        self.cut=add(self.P,mul(self.p,self.d))
        self.threshold=add(self.P,self.bias)
        self.two=hyp(LE(twice(W.O),self.p))
        self.small=hyp(LE(self.d,self.p))
        self.gap=hyp(LT(twice(prod(self.p,self.P,self.d)),sq(self.bias)))
        self.lp=le_le(D.factor(C.high[2],self.p),D.factor(C.high[2],self.P))
        self.ln=C.adj(P.scale(self.P,self.two),self.n,C.below())
        self.lcut=le_le(D.plus_l(self.P,P.scale(self.p,self.small)),self.ln)
        C.height(pa(15,self.p),2)
        C.height(pa(15,self.P),3)
        self.laws=[]
        self.prepare()
        self.row=self.build('number correct at a position',[i],self.lp,self.entry(i))
        self.score=self.build('column score',[i],self.ln,self.column(i))
        self.same=self.build('agreement of columns',[i,j],self.ln,self.equal(i,j))
        self.rep=self.build('repetitions',[j],self.lp,self.repeats(j))
        self.mass=self.build('total correct',[i],self.ln,CopyRows(C,self.row,self.p,i),1)
        self.gate=self.build('restricted total',[i,j],self.ln,self.gated(i,j),1)
        self.moment=self.build('product of row counts',[i],self.ln,self.product(i),1)
        self.labels=self.make_labels(C)

    def make_labels(self,C):return Labels(C,self.build)

    def prepare(self):pass

    def build(self,*args):
        made=self.C.sum(*args)
        self.laws.append(made)
        return self.C.family(made)

    def entry(self,t):return Indicator(self.C,lambda i:self.C.edge(t,i))
    def column(self,i):return Indicator(self.C,lambda t:self.C.edge(t,i))
    def equal(self,i,j):
        return Indicator(self.C,lambda t:matches(self.C.edge(t,i),self.C.edge(t,j)))
    def compare_bits(self,t,i,j,p,q):
        return matching(self.C.edge(t,i),self.C.edge(t,j),p,q)
    def directions(self,t,i,j,agree):return split(agree)
    def duplicate(self,i,j):return self.C.edge(add(self.n,j),i)
    def repeats(self,j):return Indicator(self.C,lambda i:self.duplicate(i,j))
    def gated(self,i,j):return GatedRow(self.C,self.row,self.p,i,j)
    def product(self,i):return ProductRows(self.C,self.row,self.p,i)

    def rep_space(self,j):return add(self.C.shift(add(self.n,self.p)),mul(j,self.p))
    def eq_space(self,i,j):
        return add(self.rep_space(self.p),mul(add(mul(j,self.p),i),self.n))

    def requirements(self):
        i,j=vs(6115,2)
        reps=new_labels(self.rep_space(j),self.d,self.p,lambda x:self.duplicate(x,j))
        agree=new_labels(self.eq_space(i,j),self.cut,self.n,self.equal(i,j).pred)
        return given([Ball(j,self.p,reps),Ball(j,self.p,Ball(i,self.p,IF(-self.duplicate(i,j),agree)))])

    def bad(self):
        i,x=vs(6117,2)
        return some([(i,self.p),(x,self.C.B)],AND(self.score(i).graph(self.n,x),LT(x,self.threshold)))

    def covers(self,i,li,score,no):
        x,b,g=score
        bad=hyp(LT(x,self.threshold))
        exhibit=put(-no.f,[(i,li),(x,b)],pair(g,bad))
        return prove_by_contra(bad.f,exhibit,no)

    def diff(self,i,j,li):
        """For bits x,y we have 2xy+1 = [x=y]+x+y."""
        def terms(t,v,w,m,s,a,c):
            return add(add(twice(v),t),m),add(add(twice(w),s),add(a,c))
        def local(t,lt,done):
            f,g=self.C.edge(t,i),self.C.edge(t,j)
            def vals(A,B):
                def given_i(p):
                    step=self.entry(t).value(i,p)
                    e=self.row(t).step(i,li,B,A,step)
                    def given_j(q):
                        V0=self.gated(suc(i),j).value(t,q,B)
                        U=self.gated(i,j).value(t,q,A)
                        a=self.equal(i,j).value(t,self.compare_bits(t,i,j,p,q))
                        c=self.column(j).value(t,q)
                        inc=[V0,U,A,B,a,c]
                        le=same_le(e if q.f==g else flip(e))
                        return done(inc,self.C.derive(*terms(W.O,*[v[0] for v in inc]),le))
                    return decide(g,given_j,given_j)
                return decide(f,given_i,given_i)
            return read([(self.row(t),i,V(6120)),(self.row(t),suc(i),V(6121))],vals)
        cols=[self.gate(suc(i),j),self.gate(i,j),self.mass(i),self.mass(suc(i)),
              self.same(i,j),self.score(j)]
        return affine(self.C,self.n,cols,terms,local)

    def empty_gate(self,j):
        def local(t,lt,done):
            def got(A):
                def side(h):
                    x=self.gated(W.Z,j).value(t,h,A)
                    le=same_le(self.row(t).zero(A)) if h.f>0 else pa(15,W.Z)
                    return done([x],le)
                return decide(self.C.edge(t,j),side,side)
            return read([(self.row(t),W.Z,V(6122))],got)
        return linear(self.C,self.n,[self.gate(W.Z,j)],lambda x:(x,W.Z),local)

    def fewer(self,j,lj,reps):
        return self.labels.bound(self.rep_space(j),self.d,le_le(self.small,self.lp),self.p,
                                 self.rep(j),self.repeats(j),inst(reps,j,lj))

    def apart(self,i,j,li,lj,h,labels):
        lab=use(many(labels,(j,lj),(i,li)),h)
        return self.labels.bound(self.eq_space(i,j),self.cut,self.lcut,self.n,
                                 self.same(i,j),self.equal(i,j),lab)

    def cross(self,j,lj,S,labels):
        """Compare a fixed column with the first i columns."""
        i=V(6123)
        C,p,n,P0=self.C,self.p,self.n,self.P
        count=self.rep(j)
        def terms(u,g,r,m):
            return add(twice(g),mul(u,n)),add(add(mul(u,self.cut),mul(P0,r)),add(m,mul(u,S[0])))
        def first(xs):
            G,T,M=xs
            h=take(self.empty_gate(j),G)
            return C.derive(*terms(W.Z,G[0],T[0],M[0]),h,h,pa(5,mul(P0,T[0])),pa(5,M[0]))
        def advance(li,prev,old,now):
            def got(A):
                G,T,M=old
                H0,T1,M1=now
                delta=take(self.diff(i,j,li),H0,G,M,M1,A,S)
                def side(h):
                    inc=self.repeats(j).value(i,h)
                    e=count.step(i,li,T1,T,inc)
                    if h.f==self.duplicate(i,j):
                        le=right(pa(10,n),self.same(i,j).bound_at(n,A))
                        bound=C.derive(A[0],add(self.cut,mul(P0,W.O)),le,pa(5,mul(p,self.d)))
                    else:
                        small=self.apart(i,j,li,lj,h,labels)
                        bound=C.adj(take(small,A),A[0],add(self.cut,mul(P0,W.Z)))
                    return C.derive(*terms(suc(i),H0[0],T1[0],M1[0]),prev,delta,bound,
                                    P.scale(P0,same_le(flip(e))))
                return decide(self.duplicate(i,j),side,side)
            return read([(self.same(i,j),n,V(6130))],got)
        cols=lambda u:[(self.gate(u,j),n),(count,u),(self.mass(u),n)]
        return fold(p,i,6124,cols,terms,first,advance)

    def tag_bound(self,j,lj,G,M,S,reps,labels):
        C,p,n,P0=self.C,self.p,self.n,self.P
        few=self.fewer(j,lj,reps)
        main=self.cross(j,lj,S,labels)
        def use_bound(T):
            return C.derive(add(twice(G[0]),mul(p,P0)),add(twice(mul(self.d,P0)),add(M[0],mul(p,S[0]))),
                            take(main,G,T,M),P.scale(P0,take(few,T)))
        return read([(self.rep(j),p,V(6131))],use_bound)


    def add_mass(self,j,lj):
        def local(t,lt,done):
            def got(A,B):
                def hit(p):
                    inc=self.entry(t).value(j,p)
                    e=self.row(t).step(j,lj,B,A,inc)
                    return done([A,self.column(j).value(t,p),B],same_le(flip(e)))
                return decide(self.C.edge(t,j),hit,hit)
            return read([(self.row(t),j,V(6132)),(self.row(t),suc(j),V(6133))],got)
        cols=[self.mass(j),self.score(j),self.mass(suc(j))]
        return linear(self.C,self.n,cols,lambda a,x,b:(add(a,x),b),local)

    def add_moment(self,j,lj):
        p=self.p
        def local(t,lt,done):
            def got(A,B,F):
                def hit(q):
                    inc=self.entry(t).value(j,q)
                    e=self.row(t).step(j,lj,B,A,inc)
                    old=self.product(j).value(t,F,A)
                    new=self.product(suc(j)).value(t,F,B)
                    gate=self.gated(p,j).value(t,q,F)
                    le=self.C.adj(P.scale(F[0],same_le(e)),new[0],add(old[0],gate[0]))
                    return done([new,old,gate],le)
                return decide(self.C.edge(t,j),hit,hit)
            return read([(self.row(t),j,V(6134)),(self.row(t),suc(j),V(6135)),
                         (self.row(t),p,V(6136))],got)
        cols=[self.moment(suc(j)),self.moment(j),self.gate(p,j)]
        return linear(self.C,self.n,cols,lambda x,y,z:(x,add(y,z)),local)

    def empty_moment(self):
        def local(t,lt,done):
            def got(X,A):
                e=self.row(t).zero(A)
                zero=trans(lift(e,lambda v:mul(X[0],v)),pa(9,X[0]))
                return done([self.product(W.Z).value(t,X,A)],same_le(zero))
            return read([(self.row(t),self.p,V(6137)),(self.row(t),W.Z,V(6138))],got)
        return linear(self.C,self.n,[self.moment(W.Z)],lambda x:(x,W.Z),local)

    def moment_upper(self,M,reps,labels):
        C,p,n,P0=self.C,self.p,self.n,self.P
        j=V(6140)
        def terms(i,z,x):
            return add(twice(z),prod(i,p,P0)),add(mul(i,add(twice(mul(self.d,P0)),M[0])),mul(p,x))
        def first(xs):
            Z0,T=xs
            h=take(self.empty_moment(),Z0)
            return C.derive(*terms(W.Z,Z0[0],T[0]),h,h,pa(5,mul(p,T[0])))
        def advance(lj,prev,old,now):
            def got(G,S):
                step=self.tag_bound(j,lj,G,M,S,reps,labels)
                add_z=take(self.add_moment(j,lj),now[0],old[0],G)
                add_x=take(self.add_mass(j,lj),old[1],S,now[1])
                return C.derive(*terms(suc(j),now[0][0],now[1][0]),prev,step,add_z,add_z,P.scale(p,add_x))
            return read([(self.gate(p,j),n,V(6145)),(self.score(j),n,V(6146))],got)
        return fold(p,j,6141,lambda i:[(self.moment(i),n),(self.mass(i),n)],terms,first,advance)

    def many_correct(self,no):
        j=V(6150)
        def terms(i,x):return mul(i,self.threshold),x
        def base(xs):return left(flip(mul0(self.threshold)),pa(5,xs[0][0]))
        def advance(lj,prev,old,now):
            def got(S):
                covers=self.covers(j,lj,S,no)
                step=take(self.add_mass(j,lj),*old,S,*now)
                return self.C.derive(*terms(suc(j),now[0][0]),prev,covers,step)
            return read([(self.score(j),self.n,V(6153))],got)
        return fold(self.p,j,6151,lambda i:[(self.mass(i),self.n)],terms,base,advance)

    def cauchy(self,M,Z0):
        """M^2 <= n Z by summing (n m_t - M)^2 >= 0."""
        p,n,m=self.p,self.n,M[0]
        def terms(i,x,z):
            return twice(prod(n,m,x)),add(mul(sq(n),z),mul(i,sq(m)))
        def local(t,lt,done):
            def got(A):
                prod0=self.product(p).value(t,A,A)
                le=self.C.adj(P.nonnegative(mul(n,A[0]),m),*terms(W.O,A[0],prod0[0]))
                return done([A,prod0],le)
            return read([(self.row(t),p,V(6154))],got)
        both=affine(self.C,n,[self.mass(p),self.moment(p)],terms,local)
        full=take(both,M,Z0)
        positive=twice_pos(self.C.high[3])
        return cancel_times(positive,self.C.derive(mul(n,sq(m)),mul(n,mul(n,Z0[0])),full))

    def theorem(self):
        reps,labels=self.requirements()
        C,p,P0=self.C,self.p,self.P
        no=hyp(-self.bad())
        def ready(M,Z0):
            lower=take(self.many_correct(no),M)
            upper=take(self.moment_upper(M,reps,labels),Z0,M)
            stats('agreement upper bound')
            sq_le=self.cauchy(M,Z0)
            center=mul(p,P0)
            shift=mul(p,self.bias)
            m=M[0]
            # M >= p(P+b). Tangency at p(P+b) gives (M-pP)^2 >= p^2 b^2.
            gap_le=C.derive(add(sq(shift),twice(mul(center,m))),add(sq(m),sq(center)),
                            P.nonnegative(m,add(center,shift)),P.scale(twice(shift),lower))
            compare=C.derive(mul(P0,sq(self.bias)),mul(P0,twice(prod(p,P0,self.d))),
                             gap_le,sq_le,P.scale(P0,upper))
            impossible=cancel_times(C.high[3],compare)
            return prove_by_contra(no.f,self.gap,impossible)
        proof=read([(self.mass(p),self.n,V(6155)),(self.moment(p),self.n,V(6156))],ready)
        return close([],[reps,labels],proof)


def prove(C):
    t=Agreement(C)
    return close([t.o,t.d,t.bias],[t.two,t.small,t.gap],pair(t.laws[1],t.theorem()))


if __name__=='__main__':export(prove,*sys.argv[1:])
