"""The clipped quadratic, with explicit existence, uniqueness and bounds.
Every graph uses natural-number addition, multiplication and comparison.
"""
from short import *


def difference(le,z,fn):
    """Call fn(d,e) with e proving lo+d=hi, given lo<=hi."""
    hi,lo=D.data(le)
    def gap_case(p):
        stmt=IF(p.f,Bex(z,suc(hi),EQ(add(lo,z),hi)))
        full=fact(stmt,W.line('pa',4,lo,hi,z))
        return get(use(full,p),z,lambda _,e:fn(z,e))
    return with_le(le,gap_case,lambda e:fn(W.Z,trans(pa(1,lo),e)))


class Reward:
    def __init__(self,C,K):
        self.C,self.K,self.cap=C,K,sq(K)
        self.top=C.small(self.cap)

    def equation(self,a,x):
        return EQ(add(x,sq(a)),twice(mul(self.K,a)))

    def graph(self,a,x):
        return AND(IF(LT(a,self.K),self.equation(a,x)),IF(LE(self.K,a),EQ(x,self.cap)))

    def make(self,p,a,x,e):
        return branch(LT(a,self.K),self.equation(a,x),EQ(x,self.cap),p,e)

    def given(self,a,x):
        return x,hyp(LT(x,self.C.B)),hyp(self.graph(a,x))

    def bound(self,a,U):
        x,_,g=U
        l,h=split(g)
        def lo(p):
            return self.C.derive(x,self.cap,same_le(use(l,p)),P.nonnegative(self.K,a))
        return decide(LT(a,self.K),lo,lambda p:same_le(use(h,p)))

    def pick(self,a,z,fn):
        K=self.K
        def lo(p):
            le=self.C.derive(sq(a),twice(mul(K,a)),P.scale(a,weak_lt(p)),pa(5,mul(K,a)))
            def take_gap(x,e):
                eq=trans(pa(3,x,sq(a)),e)
                r=self.make(p,a,x,eq)
                return fn((x,le_lt(self.bound(a,(x,None,r)),self.top),r))
            return difference(le,z,take_gap)
        def hi(p):
            return fn((self.cap,self.top,self.make(p,a,self.cap,refl(self.cap))))
        return decide(LT(a,K),lo,hi)

    def same(self,a,U,V0):
        x,_,g=U
        y,_,f=V0
        l,h=split(g)
        r,k=split(f)
        def lo(p):
            eq=combine(pa(3,sq(a),x),use(l,p),flip(use(r,p)),pa(3,y,sq(a)))
            return cancel_left(eq,x,y)
        return decide(LT(a,self.K),lo,lambda p:trans(use(h,p),flip(use(k,p))))

    def low(self,a,U,le):
        """At a=K either expression gives K^2."""
        x,_,g=U
        l,h=split(g)
        def on_edge(e):
            eq=use(h,same_le(flip(e)))
            high=lift(eq,lambda v:add(v,self.cap))
            return rw(flip(e),lambda v:self.equation(v,x),high)
        return with_le(le,lambda lt:use(l,lt),on_edge)

    def rise(self,a,U,V0):
        """rho(min(a,K)) + 2K <= rho(min(a+1,K)) + 1 + 2a."""
        K,C=self.K,self.C
        u,v=U[0],V0[0]
        lhs,rhs=add(u,twice(K)),add(suc(v),twice(a))
        def lo(p):
            e=use(proj(U[2],0),p)
            f=self.low(suc(a),V0,D.discard(a,K,p))
            return C.derive(lhs,rhs,same_le(e),same_le(flip(f)))
        def hi(p):
            e=use(proj(U[2],1),p)
            f=use(proj(V0[2],1),le_le(p,weak_lt(next_gt(a))))
            return C.derive(lhs,rhs,same_le(e),same_le(flip(f)),p,p,pa(5,W.O))
        return decide(LT(a,K),lo,hi)


class GatedRow:
    """Weight of a row if it also contains j. The row counts columns <i."""
    def __init__(self,C,row,M,i,j):
        self.C,self.row,self.cap,self.i,self.j=C,row,M,i,j

    def graph(self,s,v):
        f=self.C.edge(s,self.j)
        return AND(IF(f,self.row(s).graph(self.i,v)),IF(-f,EQ(v,W.Z)))

    def value(self,s,p,A):
        f=self.C.edge(s,self.j)
        x,b,g=A if p.f==f else (W.Z,self.C.zero,refl(W.Z))
        return x,b,branch(f,self.row(s).graph(self.i,x),EQ(x,W.Z),p,g)

    def pick(self,s,fn):
        def yes(p):
            return read([(self.row(s),self.i,V(4160))],lambda A:fn(self.value(s,p,A)))
        return decide(self.C.edge(s,self.j),yes,lambda p:fn(self.value(s,p,None)))

    def bound(self,s,U):
        x,b,g=U
        on,off=split(g)
        def yes(p):
            le=self.row(s).bound_at(self.i,(x,b,use(on,p)))
            return right(pa(10,self.cap),le)
        return decide(self.C.edge(s,self.j),yes,lambda p:left(flip(use(off,p)),pa(5,self.cap)))

    def same(self,s,U,V0):
        x,b,g=U
        y,c,h=V0
        on,off=split(g)
        yes,no=split(h)
        def eq(p):
            return self.row(s).same(self.i,(x,b,use(on,p)),(y,c,use(yes,p)))
        return decide(self.C.edge(s,self.j),eq,lambda p:trans(use(off,p),flip(use(no,p))))


class RowReward:
    def __init__(self,C,row,pay,i):
        self.C,self.row,self.pay,self.i=C,row,pay,i
        self.cap=pay.cap

    def graph(self,s,v):
        return self.form(self.row(s),self.i,v)

    def form(self,col,i,v):
        a=V(4130)
        return Bex(a,self.C.B,AND(col.graph(i,a),self.pay.graph(a,v)))

    def value(self,s,A,U):
        a,l,g=A
        x,b,f=U
        return x,b,give(self.graph(s,x),a,l,pair(g,f))

    def pick(self,s,fn):
        def ready(A):
            return self.pay.pick(A[0],V(4161),lambda U:fn(self.value(s,A,U)))
        return read([(self.row(s),self.i,V(4160))],ready)

    def unpacked(self,U,a,fn):
        x,b,f=U
        def run(l,p):
            g,h=split(p)
            return fn((a,l,g),(x,b,h))
        return get(f,a,run)

    def bound(self,s,U):
        return self.unpacked(U,V(4160),lambda A,T:self.pay.bound(A[0],T))

    def same(self,s,U,V0):
        def first(A,T):
            def second(A1,T1):
                e=self.row(s).same(self.i,A,A1)
                x,b,f=T
                return self.pay.same(A1[0],(x,b,rw(e,lambda a:self.pay.graph(a,x),f)),T1)
            return self.unpacked(V0,V(4161),second)
        return self.unpacked(U,V(4160),first)
