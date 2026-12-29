"""Arithmetic capacity for the selector. Expose all 21 premises so that
the large matrix predicate need never mention the auxiliary clock.
"""
from leanless.smooth.generic import *
from leanless.scale import positive_double,raise_squares,mul_le


def inputs():
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    log=logarithm()
    raw=[apply(specialize.copy('narrow/'+x+'_logs',log),total,laws)
         for x in ('room','scale','rank')]
    slack=apply(specialize.copy('slack',log,directory=ROOT),total,laws)
    return total,laws,log,*raw,slack


def aux_height(u):
    r=suc(u)
    m=sample_size(u)
    return add(add(m,mul(r,suc(r))),suc(suc(twice(m))))


def resources(room,scale,log):
    X,H,u,T,w,v=vs(1530,6)
    Z,O=W.Z,W.O
    size=LE(squares(doublings(O,64),3),H)
    conditions=given([LT(Z,X),log(X,H),size])
    cap=squares(H,46)
    small=given([LT(Z,i) for i in (T,w,v)]+[LE(i,cap) for i in (T,w,v)])
    a,b,c=vs(1550,3)
    r=suc(u)
    m=sample_size(u)
    h=aux_height(u)
    def root(lu,info):
        floors,bounds=split(info)
        pt,pw,pv=small[:3]
        def fit(la,lb,lc,data):
            ra,rb,rc,sq,e0,e1,e2=split(data,7)
            f=mul(twice(w),twice(T))
            g=mul(mul(m,suc(suc(r))),twice(w))
            k=twice(mul(v,m))
            pr=at(D.zgt,u)
            pm=product(pr,twice_pos(product(pr,pr)))
            pf=product(twice_pos(pw),twice_pos(pt))
            pg=product(product(pm,at(D.zgt,suc(r))),twice_pos(pw))
            pk=twice_pos(product(pv,pm))
            j=add(m,mul(r,suc(r)))
            jh=add_pos_left(j,at(D.zgt,suc(twice(m))))
            mh=le_lt(D.in_sum(m,mul(r,suc(r))),jh)
            up=right(pa(12,suc(r),r),D.factor(at(D.zgt,r),r))
            hi=right(pa(3,mul(r,suc(r)),m),D.in_sum(mul(r,suc(r)),m))
            uh=weak_lt(le_lt(le_le(weak_lt(at(D.gt,u)),le_le(up,hi)),jh))
            available=law(room,X,h,u,m,f,g,k,H,a,b,c,conditions[0],pf,pg,pk,conditions[1],ra,rb,rc,sq,uh,mh,e0,e1,e2)
            A,y,q,t,K,N=vs(1460,6)
            def got(lA,ly,lq,lt,lK,lN,g):
                big,base,dy,rk,zero,top,tick,q1,rK,rN,inside,enough,qb,qc=split(g,14)
                hs=pack(big,base,dy,rk,lq,pa(15,h),lt,zero,top,tick,q1,pa(15,h),lK,rK,lN,rN,inside,pw,enough,qb,qc)
                box=[(A,X),(y,suc(A)),(q,A),(t,mul(A,X)),(K,suc(q)),(N,suc(q))]
                return put(some(box,hs.f),list(zip([A,y,q,t,K,N],[lA,ly,lq,lt,lK,lN])),hs)
            return wrap_ex(available,[A,y,q,t,K,N],got)
        result=wrap_ex(law(bounds,T,w,v,*small),[a,b,c],fit)
        out=pair(floors,close([T,w,v],small,result))
        return give(Bex(u,H,out.f),u,lu,out)
    return close([X,H],conditions,get(law(scale,X,H,*conditions),u,root))


def padding(h):return add(h,doublings(W.O,512))
def limit(U):return twice(mul(U,squares(twice(W.O),512)))


def padding_size(h):
    # Derive (2^64)^8 <= h+2^512 by squared sequences.
    O=W.O
    k=64
    power=refl(doublings(O,k))
    for _ in range(3):
        v=doublings(O,k)
        eq=pa(10,v)
        for j in range(k):
            z=doublings(O,j)
            eq=trans(pa(14,v,z,z),lift(eq,twice))
        power=trans(lift(power,lambda z:mul(z,z)),eq)
        k*=2
    bottom=doublings(O,512)
    return le_le(same_le(power),right(pa(3,bottom,h),D.in_sum(bottom,h)))


def setup_frame(rank,package):
    h,B,U,b,X=vs(1580,5)
    frame,raw=open_n(at(rank,h,B,U,b),4)
    H=padding(h)
    enough=padding_size(h)
    def witness(lx,g):
        px,logx=split(g)
        out=pack(px,logx,law(package,X,H,px,logx,enough))
        return give(Bex(X,limit(U),out.f),X,lx,out)
    return close([h,B,U,b],frame,get(raw,X,witness))


def test():
    start('supply')
    total,laws,log,room,scale,rank,slack=inputs()
    stats('capacity')
    source=setup_frame(rank,resources(room,scale,log))
    finish(pack(total,laws,source,slack))


if __name__=='__main__':test()
