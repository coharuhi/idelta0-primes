"""Remove radix and storage hypotheses from the exact counter.
The final variables X,H,N are ordinary numbers. H is the project's
bounded floor logarithm of X. Pad up to H >= 2^512 as in the draft.
"""
from leanless.smooth.supply import *
from leanless.orbit import packed


def large_inputs():
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    raw=[apply(specialize.copy('narrow/'+x+'_logs',log),total,laws)
         for x in ('room','scale')]
    return log,*raw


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


def capacity():
    log,room,scale=large_inputs()
    stats('logarithms')
    X,H,u=vs(1800,3)
    O,Z=W.O,W.Z
    K=squares(H,16)
    size=LE(squares(doublings(O,64),3),H)
    px,lx,high=initial=given([LT(Z,X),log(X,H),size])
    A,m,q,t,C,D0=vs(1810,6)
    a,b,c=vs(1820,3)
    h=aux_height(u)
    r=suc(u)
    def root(lu,data):
        floors,bounds=split(data)
        _,mid,top=split(floors,3)
        pr=at(D.zgt,u)
        pr8=pr
        for _ in range(3):pr8=product(pr8,pr8)
        ph=lt_le(pr8,mid)
        pk=ph
        for _ in range(16):pk=product(pk,pk)
        fits=smaller(H,ph,16,46)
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
            available=law(room,X,h,u,M,f,g,k,H,a,b,c,px,pf,pg,pkk,lx,ra,rb,rc,sq,uh,mh,e0,e1,e2)
            # H <= r^16 and r^2 <= h. Hence H^256 <= h^2048.
            low=le_le(mul_le(pa(15,r),weak_lt(at(D.gt,r))),le_le(hi,weak_lt(jh)))
            plen=le_le(raise_squares(top,8),raise_squares(low,11))
            small=le_le(le_le(weak_lt(at(D.gt,h)),weak_lt(at(D.gt,suc(h)))),
                        le_le(D.factor(at(D.zgt,suc(h)),suc(suc(h))),sq))
            vsK=le_le(raise_squares(small,11),smaller(H,ph,11,16))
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
    witness=get(law(scale,X,H,*initial),u,root)
    return close([X,H],initial,witness)


if __name__=='__main__':
    packed.install()
    start('capacity')
    W.out.name=path('capacity')
    finish(capacity())
