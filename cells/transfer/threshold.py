"""Quadratic digit test and counting an initial and a final segment.
Which direction is needed depends on whether the count comes from the
children or from the representative subset in a parent row.
"""
from reading import *


def test(K,a,d):
    r=V(4700)
    return Bex(r,K,AND(LE(sq(r),d),LE(K,add(a,r))))


def actual(C,pay,a,z,fn):
    target=Bex(z,C.B,pay.graph(a,z))
    exist=pay.pick(a,V(4701),lambda U:give(target,*U))
    return get(exist,z,lambda l,g:fn((z,l,g)))


def criterion(C,pay,a,U,d,ld,old,p):
    """For d<q the existential test is equivalent to q<=d+reward."""
    K=pay.K
    q=sq(K)
    x=U[0]
    goal=test(K,a,d)
    def lower(r,le):
        # If r^2 <= d < K^2 then r<K.
        neg=hyp(LE(K,r))
        bad=le_lt(le,ld)
        return prove_by_contra(neg.f,bad,mul_le(neg,neg))

    def via(r,large,complement):
        # large gives K<=a+r. complement proves reward+r^2=q.
        if old:
            z=V(4703)
            def witness(_,pair0):
                small,sz=split(pair0)
                if r==W.Z:le=pa(5,z)
                else:le=C.derive(r,z,sz,same_le(large))
                bound=le_le(mul_le(le,le),small)
                return C.derive(q,add(d,x),same_le(flip(complement)),bound)
            return get(p,z,witness)
        bound=C.derive(sq(r),d,p,same_le(complement))
        size=right(flip(pa(1,a)),large) if r==W.Z else same_le(flip(large))
        return give(goal,r,lower(r,bound),pair(bound,size))

    def low(lt):
        eq=use(proj(U[2],0),lt)
        # A strict additive gap guarantees that this branch always uses a variable.
        r=V(4702)
        formula=IF(lt.f,Bex(r,suc(K),EQ(add(a,r),K)))
        diff=use(fact(formula,W.line('pa',4,a,K,r)),lt)
        def gap(_,e):
            # With K=a+r and x+a^2=2Ka we have x+r^2=K^2.
            e0=rw(flip(e),lambda y:EQ(add(x,sq(a)),twice(mul(y,a))),eq)
            left0=add(x,sq(r))
            right0=sq(add(a,r))
            side=C.derive(left0,right0,same_le(e0))
            rev=C.derive(right0,left0,same_le(flip(e0)))
            id0=trans(D.anti(side,rev),lift(e,sq))
            return via(r,e,id0)
        return get(diff,r,gap)

    def high(ge):
        e=use(proj(U[2],1),ge)
        complement=trans(C.norm(add(x,sq(W.Z)),x),e)
        return via(W.Z,ge,complement)
    return decide(LT(a,K),low,high)


def segment(C,col,indicator,limit,start,n,A,Y,upper_end,old,unit,enforce=None):
    """Compare Y, the reading at start+n, with A + unit*n.
    If old, prove Y<=A+unit*n. Otherwise prove the reverse.
    """
    t=V(4710)
    def terms(i,x):
        target=add(A[0],i) if unit else A[0]
        return (x,target) if old else (target,x)
    def first(vals):
        e=col.same(start,move_index(col,pa(1,start),vals[0]),A)
        if unit:e=trans(e,flip(pa(1,A[0])))
        return same_le(e if old else flip(e))

    def advance(lt,prev,before,now):
        k=add(start,t)
        lk=lt_le(D.add_l(start,lt),upper_end)
        X=move_index(col,C.norm(add(start,suc(t)),suc(k)),now[0])
        def inc(U):
            e=col.step(k,lk,X,before[0],U)
            if old:
                bound=indicator.bound(k,U) if unit else pa(15,W.Z)
            else:
                bound=pa(15,W.O) if unit else pa(5,U[0])
            le=C.adj(plus_bounds(prev,bound),*terms(suc(t),D.data(e)[1]))
            return (left if old else right)(flip(e),le)
        if enforce is None:return indicator.pick(k,inc)
        value=indicator.value(k,enforce(t,lt))
        assert value[0]==(W.O if unit else W.Z)
        return inc(value)

    assert D.data(upper_end)==(limit,add(start,n))
    result=fold(n,t,4711,lambda u:[(col,add(start,u))],terms,first,advance)
    return take(result,Y)


def digits(C,pay,col,indicator,length,start,end_bound,A,Y,a,U,old,link):
    """Split the q digits after q-reward. link(d,ld) states the indicated
    direction between the observed test at start+d and the quadratic test.
    """
    q,x=pay.cap,U[0]
    def split_at(z,e0):
        # x+z=q, so the first z digits fail and the last x pass.
        e=trans(pa(3,z,x),e0)
        cut0=add(start,z)
        total=add(cut0,x)
        end=trans(pa(2,start,z,x),lift(e,lambda v:add(start,v)))
        hi=left(flip(end),end_bound)
        low=le_le(D.in_sum(cut0,x),hi)
        def first(d,ld):
            less=D.H(e,add_lt(ld,x))
            ldq=lt_le(ld,le_le(D.in_sum(z,x),same_le(e)))
            accept=indicator.pred(add(start,d))
            test0=use(link(d,ldq),hyp(accept))
            cmp=criterion(C,pay,a,U,d,ldq,True,test0)
            return prove_by_contra(accept,less,cmp)
        def last(t,lt):
            d=add(z,t)
            ldq=D.H(e,D.add_l(z,lt))
            cmp=C.derive(q,add(d,x),same_le(flip(e)),pa(5,t))
            hit=criterion(C,pay,a,U,d,ldq,False,cmp)
            real=use(link(d,ldq),hit)
            return rw(flip(pa(2,start,z,t)),indicator.pred,real)
        def ready(Mid):
            low_part=segment(C,col,indicator,length,start,z,A,Mid,low,old,False,first if old else None)
            Y0=move_index(col,flip(end),Y)
            high_part=segment(C,col,indicator,length,cut0,x,Mid,Y0,hi,old,True,None if old else last)
            if old:return le_le(high_part,D.add_r(low_part,x))
            return le_le(D.add_r(low_part,x),high_part)
        return read([(col,cut0,V(4714))],ready)
    return difference(pay.bound(a,U),V(4715),split_at)
