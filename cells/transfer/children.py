"""The children of a single parent block. Prove the size and tangent
inequalities from ownership, without any assumed tally or summation law.
"""
from incidence import *


class CopyRows:
    def __init__(self,C,row,M,j):
        self.C,self.row,self.cap,self.j=C,row,M,j

    def graph(self,u,x):return self.row(u).graph(self.j,x)

    def pick(self,u,fn):
        return read([(self.row(u),self.j,V(4160))],fn)

    def bound(self,u,A):
        return right(pa(10,self.cap),self.row(u).bound_at(self.j,A))

    def same(self,u,A,B):
        return self.row(u).same(self.j,A,B)


def single_change(N,which,occurs,cols,base,increments,indices=None):
    """Two sums agree except for one unit increase at which<N.
    A single sum (one column) is compared with constant zero.
    """
    t=V(4400)
    def prop(u,x,y=W.Z):
        f=LT(which,u)
        return AND(IF(f,EQ(x,suc(y))),IF(-f,EQ(x,y)))

    def result(u,vals,p,e):
        x=vals[0][0]
        y=vals[1][0] if len(vals)==2 else W.Z
        return branch(LT(which,u),EQ(x,suc(y)),EQ(x,y),p,e)

    def first(vals):
        return result(W.Z,vals,pa(5,which),base(*vals))

    def advance(lt,prev,old,now):
        yes,no=split(prev)
        def done(pos,prev_eq,new_hit):
            def finish(e):return result(suc(t),now,pos,e)
            return increments(t,lt,old,now,prev_eq,new_hit,finish)
        def past(p):
            return done(lt_trans(p,next_gt(t)),use(yes,p),p)
        def here(e):
            return done(L(flip(e),next_gt(t)),use(no,same_le(flip(e))),e)
        def ahead(p):
            return done(D.discard(t,which,p),use(no,weak_lt(p)),p)
        return tri(which,t,past,here,ahead)
    def at_index(u):return list(zip(cols,indices(u) if indices else [u]*len(cols)))
    proof=induct(N,t,4401,at_index,prop,first,advance)
    vals=[c.given(r,v) for (c,r),v in zip(at_index(N),vs(4406,len(cols)))]
    return claim(vals,use(proj(take(proof,*vals),0),occurs))


def at_unique(t,u,lt,comp,hit,only,pred):
    """The predicate at t is true iff t is the indicated index u."""
    if comp.f==EQ(u,t):return rw(comp,pred,hit)
    eq=use(inst(only,t,lt),hyp(pred(t)))
    if comp.f==LT(u,t):bad=D.H(eq,comp)
    else:bad=D.L(eq,comp)
    return prove_by_contra(pred(t),bad,pa(15,u))


class Children(Board):
    def __init__(self,C):
        super().__init__(C,exact=True)
        j=V(4004)
        self.lq=le_le(mul_le(self.inputs[1],self.inputs[1]),D.factor(C.high[1],sq(C.H)))
        self.lq=le_le(self.lq,right(pa(12,self.P,self.p),D.factor(C.high[3],self.p)))
        self.count=self.build('child mass',[j],self.lq,CopyRows(C,self.child,self.M,j),1)
        self.childpay=self.build('child reward',[],self.lq,
                                 RowReward(C,self.child,self.pay,self.M),1)()

    def child(self,t):return self.row(add(self.S,t))

    def assigned(self,t,j):return self.C.edge(add(self.S,t),j)

    def partition(self):
        j,r,t,x=vs(4410,4)
        q,M=self.q,self.M
        only=Ball(t,q,IF(self.assigned(t,j),EQ(t,r)))
        membership=Ball(j,M,Bex(r,q,AND(self.assigned(r,j),only)))
        cap=Ball(t,q,schema([self.child(t).given(M,x)],LE(x,self.K)))
        return given([membership,cap])

    def add_mass(self,j,lj,ownership):
        """One representative is in just one child."""
        q=self.q
        oldcol,newcol=self.count(j),self.count(suc(j))
        def owner(r,lr,hit,only):
            def base(A,B):return trans(newcol.zero(A),flip(oldcol.zero(B)))
            def increments(t,lt,old,now,eq,comp,done):
                yes=at_unique(t,r,lt,comp,hit,only,lambda x:self.assigned(x,j))
                def step(A,B):
                    val=self.entry(add(self.S,t)).value(j,yes)
                    e=self.child(t).step(j,lj,B,A,val)
                    f=newcol.step(t,lt,now[0],old[0],B)
                    g=oldcol.step(t,lt,now[1],old[1],A)
                    use_eq=combine(lift(eq,lambda v:add(v,B[0])),
                                   lift(e,lambda v:add(D.data(eq)[1],v)))
                    rhs=suc(D.data(g)[1]) if comp.f!=LT(t,r) else D.data(g)[1]
                    end=lift(flip(g),suc) if comp.f!=LT(t,r) else flip(g)
                    return done(combine(f,use_eq,self.C.norm(D.data(use_eq)[1],rhs),end))
                return read([(self.child(t),j,V(4420)),(self.child(t),suc(j),V(4421))],step)
            return single_change(q,r,lr,[newcol,oldcol],base,increments)
        r=V(4422)
        return get(inst(ownership,j,lj),r,lambda lr,p:owner(r,lr,*split(p)))

    def mass(self,ownership):
        q,M=self.q,self.M
        col=self.count(W.Z)
        def local(t,lt,done):
            def entry(A):return done([A],same_le(self.child(t).zero(A)))
            return read([(self.child(t),W.Z,V(4430))],entry)
        empty=linear(self.C,q,[col],lambda x:(x,W.Z),local)
        def first(xs):return D.anti(take(empty,*xs),pa(5,xs[0][0]))
        j=V(4431)
        def advance(lj,prev,old,now):
            e=take(self.add_mass(j,lj,ownership),*now,*old)
            return trans(e,lift(prev,suc))
        return induct(M,j,4432,lambda u:[(self.count(u),q)],lambda u,x:EQ(x,u),first,advance)

    def tangent(self,cap):
        q,M,K,C=self.q,self.M,self.K,self.C
        def terms(t,x,v):
            return add(mul(sq(q),v),twice(prod(q,M,x))),add(twice(prod(q,q,K,x)),mul(t,sq(M)))
        def local(t,lt,done):
            def entry(A):
                a=A[0]
                le=take(inst(cap,t,lt),A)
                def ready(U):
                    v=U[0]
                    e=self.pay.low(a,U,le)
                    score=RowReward(C,self.child,self.pay,M).value(t,A,U)
                    bound=C.derive(*terms(W.O,a,v),P.scale(sq(q),same_le(e)),
                                   P.nonnegative(mul(q,a),M))
                    return done([A,score],bound)
                return self.pay.pick(a,V(4441),ready)
            return read([(self.child(t),M,V(4440))],entry)
        return affine(C,q,[self.count(M),self.childpay],terms,local)

    def size(self,cap):
        def local(t,lt,done):
            def entry(A):
                le=take(inst(cap,t,lt),A)
                return done([A],right(flip(eq1(self.K)),le))
            return read([(self.child(t),self.M,V(4440))],entry)
        return affine(self.C,self.q,[self.count(self.M)],lambda t,x:(x,mul(t,self.K)),local)

    def merge(self,ownership,cap,degree,pairs):
        q,M,K,C=self.q,self.M,self.K,self.C
        v,w,a=vs(4450,3)
        Vpay=self.childpay.given(q,v)
        Wpay=self.score(M).given(self.S,w)
        def ready(A):
            e=take(self.mass(ownership),A)
            stats('partition')
            size=left(e,take(self.size(cap),A))
            le=take(self.tangent(cap),A,Vpay)
            def terms(x):
                return LE(add(mul(sq(q),v),twice(prod(q,M,x))),add(twice(prod(q,q,K,x)),mul(q,sq(M))))
            change=rw(e,terms,le)
            target=add(mul(q,v),sq(M)),twice(prod(q,K,M))
            tan=cancel_times(self.positive,C.derive(mul(q,target[0]),mul(q,target[1]),change))
            stats('child tangent')
            gain=take(self.gain(degree,pairs),Wpay)
            return self.conclude(v,size,tan,w,gain)
        return claim([Vpay,Wpay],read([(self.count(M),q,a)],ready))


def prove(C):
    t=Children(C)
    conditions=[*t.partition(),*t.conditions()]
    claim0=close([],conditions,t.merge(*conditions))
    return close([t.K,t.M],t.inputs,pack(*t.laws,claim0))


if __name__=='__main__':export(prove,*sys.argv[1:])
