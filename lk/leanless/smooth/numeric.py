"""Integrate the single-stage and product arguments with the original frame."""
from leanless.smooth.iterate import *
from leanless.smooth.supply import padding,limit
from leanless.scale import mul_le,raise_squares,positive_double
from leanless.padded import enlarge
from assemble import read_goal


def climb(p,start,stop):
    t=D.data(p)[1]
    result=pa(15,squares(t,start))
    p=positive_power(p,start)
    for _ in range(start,stop):
        result=le_le(result,D.factor(p,D.data(p)[1]))
        p=product(p,p)
    return result


def two_le_H(h):
    x=twice(W.O)
    bound=pa(15,x)
    for i in range(1,512):
        bound=le_le(bound,D.in_sum(x,x))
        x=twice(x)
    return le_le(bound,right(pa(3,x,h),D.in_sum(x,h)))


def bound_succ(n,hi,positive,two):
    # n <= p and 2 <= p give n+1 <= p^2.
    p=D.data(hi)[0]
    up=plus_bounds(hi,le_le(weak_lt(at(D.gt,W.O)),two))
    rhs=D.times_r(two,positive)
    eq=trans(distribute_right(W.O,W.O,p),lift(eq1(p),twice))
    return le_le(up,left(eq,rhs))


def lengths(u,H0,large,low):
    r=suc(u)
    m=sample_size(u)
    K=doublings(W.O,16)
    pr=at(D.zgt,u)
    pm=product(pr,twice_pos(product(pr,pr)))
    k0=large
    for j in reversed(range(16,64)):
        x=doublings(W.O,j)
        k0=le_le(D.in_sum(x,x),k0)
    two=k0
    for j in reversed(range(1,16)):
        x=doublings(W.O,j)
        two=le_le(D.in_sum(x,x),two)
    r3=mul(mul(r,r),r)
    r4=squares(r,2)
    norm,adj,derive=setup_normal([r])
    m4=adj(mul_le(two,pa(15,r3)),m,r4)
    k4=le_le(k0,climb(pr,0,2))
    capacity=le_le(mul_le(m4,k4),low)
    room=le_le(m4,le_le(climb(pr,2,3),low))
    return pm,room,capacity


def frame_use(core,package,depth=15,tree=None):
    total,laws,supply,slack=split(package,4)
    h,B,U,b,n,C=xs=vs(940,6)
    H0=padding(h)
    frame,raw=open_n(at(supply,h,B,U,b),4)
    hs,axes,proofs=enlarge(h,B,U,b,46)
    assert hs==[p.f for p in frame]
    h1,B1,U1,b1=axes
    assert h1==H0
    base4=proofs[:4]
    ph=proofs[5]
    broad=L(pa(10,squares(H0,46)),proofs[6])
    size=le_lt(climb(ph,depth,46),broad)
    dn,domain,precision=given([dy(n),LE(n,squares(H0,42)),LE(C,squares(H0,9))])
    pn=proj(dn,0)
    below=weak_lt(le_lt(le_le(domain,climb(ph,42,46)),broad))
    X,u,j=vs(946,3)
    m=sample_size(u)
    M=squares(m,16)
    R0=count_labels(n)
    rows=mul(n,R0)
    slots=suc(M)
    pRows=product(pn,product(at(D.zgt,n),pn))
    two=two_le_H(h)
    pn2=le_le(two,climb(ph,0,42))
    n1=bound_succ(n,domain,positive_power(ph,42),pn2)
    swapped=pa(12,n,mul(suc(n),n))
    # n*((n+1)*n)=(n+1)*(n*n).
    shift=trans(swapped,pa(11,suc(n),n,n))
    allowed_rows=le_le(left(flip(shift),mul_le(n1,mul_le(domain,domain))),climb(ph,44,46))
    w=V(878)
    pw,lw=given([LT(W.Z,w),LT(w,suc(M))])
    pslot=at(D.zgt,M)
    stats('frame')
    def at_log(lj,entry):
        logn=proj(entry,0)
        def xgiven(lX,record):
            px,lx,root=split(record,3)
            def choices(lu,p):
                floor,bounds=split(p)
                large,low,high=split(floor,3)
                pm,mh,cap=lengths(u,H0,large,low)
                profit,fit=split(law(slack,suc(u),H0,n,j,C,large,low,high,pn,logn,domain,precision))
                lim=fit if depth==15 else hyp(LE(M,squares(H0,depth)))
                allowed=le_le(fit,climb(ph,15,46))
                w0=le_le(D.from_succ(w,M,lw),allowed)
                slot=bound_succ(M,fit,positive_power(ph,15),le_le(two,climb(ph,0,15)))
                size_slot=le_le(slot,climb(ph,16,46))
                cells=law(bounds,rows,w,slots,pRows,pw,pslot,allowed_rows,w0,size_slot)
                stock=intro_all([(w,suc(M))],intro(pw.f,cells))
                hs=[*base4,pn,pm,below,mh,ph,size,lim,dn,total,laws,logn,cap,stock,refl(M),profit]
                info=at(core,*axes,n,u,M,X,j,C)
                for k,cond in enumerate(hs):
                    check(-W.expr[info.f][1],cond)
                    info=use(info,cond)
                if depth!=15:info=intro(lim.f,info)
                return give(Bex(u,H0,info.f),u,lu,info)
            return get(root,u,choices)
        return get(raw,X,xgiven)
    ok=get(law(total,n,pn),j,at_log)
    conditions=[*frame,dn,domain,precision]
    if tree is not None:
        if depth!=15:
            # Small-depth development runs keep the extra size premise visible.
            guard=hyp(Ball(u,H0,LE(M,squares(H0,depth))))
            conditions.append(guard)
            target=law(tree,*axes,n,C,*base4,pn,ph,size,dn)
            goal=-W.expr[target.f][1]
            def fix(lu,h):
                return give(goal,u,lu,use(h,inst(guard,u,lu)))
            ok=get(ok,u,fix)
        ready=law(tree,*axes,n,C,*base4,pn,ph,size,dn)
        expected=-W.expr[ready.f][1]
        ok=use(ready,get(ok,u,lambda lu,data:give(expected,u,lu,data)))
    return close(xs,conditions,ok)


def test(depth):
    start('numeric'+str(depth))
    package=hyp(read_goal(ROOT/'supply.goal'))
    th=hyp(read_goal(ROOT/('iterate'+str(depth)+'.goal')))
    final=frame_use(th,package,depth)
    finish(close([],[package,th],final))


if __name__=='__main__':test(int(sys.argv[1]))
