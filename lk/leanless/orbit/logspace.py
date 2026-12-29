"""Remove radix and storage hypotheses from the exact counter.
The final variables X,H,N are ordinary numbers. H is the project's
bounded floor logarithm of X. Use H >= 2^512, or H >= 2^256 in the shorter proof.
"""
from leanless.smooth.supply import *
from leanless.orbit import packed


def named_log(log,total,laws):
    # A bounded witness prevents copies of a large input term at every
    # position of the arithmetic log graph when specializing scale_logs.
    t=V(1980)
    def graph(x,k):return Bex(t,suc(x),AND(EQ(t,x),log(t,k)))
    def wrap(x,k,pr):
        return give(graph(x,k),x,at(D.gt,x),pair(refl(x),pr))
    def read(x,k,pr):
        def unpacked(_,data):
            eq,lv=split(data)
            return rw(eq,lambda v:log(v,k),lv)
        return get(pr,t,unpacked)
    x,k,j=vs(1310,3)
    px=hyp(LT(W.Z,x))
    def witness(lk,data):
        lx,uniq=split(data)
        other=hyp(graph(x,j))
        same=gen(j,intro(other.f,law(uniq,j,read(x,j,other))))
        obj=pair(wrap(x,k,lx),same)
        return give(Bex(k,x,obj.f),k,lk,obj)
    first=close([x],[px],get(law(total,x,px),k,witness))
    x,k=vs(1440,2)
    zero,step=split(laws)
    here=hyp(graph(x,k))
    even,odd=split(law(step,x,k,read(x,k,here)))
    nxt=pair(wrap(twice(x),suc(k),even),wrap(suc(twice(x)),suc(k),odd))
    second=pair(wrap(W.O,W.Z,zero),close([x,k],[here],nxt))
    return graph,first,second,wrap


def large_inputs(short):
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    if short:
        graph,total,laws,wrap=named_log(log,total,laws)
    else:
        graph,wrap=log,lambda x,k,p:p
    room=apply(specialize.copy('narrow/room_logs',graph),total,laws)
    folder=ROOT/'certs' if short else None
    scale=apply(specialize.copy('narrow/scale_logs',graph,directory=folder),total,laws)
    return log,room,scale,wrap


def smaller(x,px,low,high):
    n=squares(x,low)
    yes=px
    for _ in range(low):yes=product(yes,yes)
    le=pa(15,n)
    for _ in range(low,high):
        le=le_le(le,D.factor(yes,n))
        n=mul(n,n)
        yes=product(yes,yes)
    return le


def length_bound(x,short):
    if not short:return squares(x,8)
    y=squares(x,6)
    return mul(y,mul(y,y))


def length_mono(p,short):
    if not short:return raise_squares(p,8)
    q=raise_squares(p,6)
    return mul_le(q,mul_le(q,q))


def cube_square(a):
    # (a*a)*(b*b) = (a*b)*(a*b), for b=a*a.
    b=mul(a,a)
    return D.combine(pa(11,a,a,mul(b,b)),
                     lift(flip(pa(11,a,b,b)),lambda v:mul(a,v)),
                     lift(pa(12,a,b),lambda v:mul(a,mul(v,b))),
                     lift(pa(11,b,a,b),lambda v:mul(a,v)),
                     flip(pa(11,a,b,mul(a,b))))


def short_span(u,h,near):
    # The first failing eighth power gives H <= (r+1)^8.
    # h - (r+1)^3 = 5u^3 + 13u^2 + 9u + 2, with r = u+1.
    def num(n):
        t=W.O
        for _ in range(1,n):t=suc(t)
        return t
    extra=add(mul(num(5),mul(u,mul(u,u))),
              add(mul(num(13),mul(u,u)),add(mul(num(9),u),num(2))))
    b=suc(suc(u))
    cube=mul(b,mul(b,b))
    norm,_,_=setup_normal()
    low=right(norm(add(cube,extra),h),D.in_sum(cube,extra))
    upper=length_mono(near,True)
    eq=refl(cube)
    for k in range(9):
        eq=trans(cube_square(squares(b,k)),lift(eq,lambda v:mul(v,v)))
    return le_le(right(eq,upper),raise_squares(low,9))


def capacity(short=False):
    depth=9 if short else 11
    log,room,scale,wrap=large_inputs(short)
    stats('logarithms')
    X,H,u=vs(1800,3)
    O,Z=W.O,W.Z
    K=squares(H,16)
    size=LE(squares(doublings(O,32 if short else 64),3),H)
    px,lx,high=initial=given([LT(Z,X),log(X,H),size])
    logX=wrap(X,H,lx)
    A,m,q,t,C,D0=vs(1810,6)
    a,b,c=vs(1820,3)
    h=aux_height(u)
    r=suc(u)
    def root(lu,data):
        floors,bounds=split(data)
        _,mid,top,*near=split(floors,4 if short else 3)
        pr=at(D.zgt,u)
        pr8=pr
        for _ in range(3):pr8=product(pr8,pr8)
        ph=lt_le(pr8,mid)
        pk=ph
        for _ in range(16):pk=product(pk,pk)
        fits=pa(15,K) if short else smaller(H,ph,16,46)
        def got(la,lb,lc,info):
            ra,rb,rc,sq,e0,e1,e2=split(info,7)
            f=mul(twice(K),twice(K))
            M=sample_size(u)
            g=mul(mul(M,suc(suc(r))),twice(K))
            k=twice(mul(K,M))
            pm=product(pr,twice_pos(product(pr,pr)))
            pf=product(twice_pos(pk),twice_pos(pk))
            pg=product(product(pm,at(D.zgt,suc(r))),twice_pos(pk))
            pkk=twice_pos(product(pk,pm))
            j=add(M,mul(r,suc(r)))
            jh=add_pos_left(j,at(D.zgt,suc(twice(M))))
            mh=le_lt(D.in_sum(M,mul(r,suc(r))),jh)
            up=right(pa(12,suc(r),r),D.factor(at(D.zgt,r),r))
            hi=right(pa(3,mul(r,suc(r)),M),D.in_sum(mul(r,suc(r)),M))
            uh=weak_lt(le_lt(le_le(weak_lt(at(D.gt,u)),le_le(up,hi)),jh))
            available=law(room,X,h,u,M,f,g,k,H,a,b,c,px,pf,pg,pkk,logX,ra,rb,rc,sq,uh,mh,e0,e1,e2)
            if short:
                plen=short_span(u,h,near[0])
            else:
                # H <= r^16 and r^2 <= h. Hence H^256 <= h^2048.
                low=le_le(mul_le(pa(15,r),weak_lt(at(D.gt,r))),le_le(hi,weak_lt(jh)))
                plen=le_le(raise_squares(top,8),raise_squares(low,11))
            small=le_le(le_le(weak_lt(at(D.gt,h)),weak_lt(at(D.gt,suc(h)))),
                        le_le(D.factor(at(D.zgt,suc(h)),suc(suc(h))),sq))
            vsK=le_le(raise_squares(small,depth),smaller(H,ph,depth,16))
            enough=le_le(mul_le(vsK,pa(15,K)),mul_le(D.in_sum(K,K),D.in_sum(K,K)))
            pos=lt_le(pm,weak_lt(mh))
            def take(lA,lm,lq,lt,lC,lD,field):
                big,base,dy,rk,zero,peak,tick,q1,rK,rN,inside,fund,qb,qc=split(field,14)
                # (2K)(2K) <= C <= q < A
                cq=D.from_succ(C,q,lC)
                lim=le_lt(le_le(enough,fund),le_lt(cq,lq))
                obj=pack(big,base,dy,rk,pos,lt_trans(q1,lq),lim,plen,small)
                box=[(A,X),(m,suc(A))]
                return put(some(box,obj.f),[(A,lA),(m,lm)],obj)
            return wrap_ex(available,[A,m,q,t,C,D0],take)
        branch=law(bounds,K,K,K,pk,pk,pk,fits,fits,fits)
        val=wrap_ex(branch,[a,b,c],got)
        return give(Bex(u,H,val.f),u,lu,val)
    witness=get(law(scale,X,H,px,logX,high),u,root)
    return close([X,H],initial,witness)


if __name__=='__main__':
    packed.install()
    start('capacity')
    W.out.name=path('capacity')
    import sys
    finish(capacity('--short' in sys.argv))
