"""Put h+2^512 places in a radix above (h+2^512)^(2^15)."""
from common import *
from leanless.clock import law
from leanless.scale import doublings,squares
from leanless.tiny import vs
from proof.library.large_normal import setup_normal
import polynomial as P
import reuse


def rank(A,b,i,z):
    x,y,k=vs(240,3)
    l,r=vs(280,2)
    even=Bex(k,suc(x),EQ(twice(k),x))
    dy=AND(LT(W.Z,z),Ball(x,suc(z),Ball(y,suc(z),chain(EQ(mul(x,y),z),LT(W.O,x),even))))
    return AND(dy,Bex(l,suc(z),AND(EQ(add(z,l),add(W.O,mul(A,l))),
          Bex(r,suc(z),EQ(l,add(mul(b,r),i))))))


def addition():
    Z,O=W.Z,W.O
    A,b,i,j,x,y,w,v,k,l=vs(1950,10)
    pb=hyp(LT(Z,b))
    base=hyp(EQ(A,suc(b)))
    left0,right0=hyp(rank(A,b,i,x)),hyp(rank(A,b,j,y))
    dy=law(reuse.copy('capacity/product'),x,proj(left0,0),y,proj(right0,0))
    norm,_,_=setup_normal()
    def solve(x,w,eq):
        exp=add(O,mul(b,w))
        align=combine(pa(3,w,x),eq,lift(base,lambda a:add(O,mul(a,w))),
                      norm(add(O,mul(suc(b),w)),add(w,exp)))
        return cancel_left(align,x,exp)
    def first(_,data):
        rel,rest=split(data)
        ex=solve(x,w,rel)
        def second(_,more):
            rel2,rest2=split(more)
            ey=solve(y,v,rel2)
            def got(_,ek):
                def finish(_,el):
                    p=mul(x,y)
                    t=add(add(w,v),mul(b,mul(w,v)))
                    q=add(add(k,l),mul(w,v))
                    a0=P.both(ex,ey,mul)
                    expanded=trans(a0,norm(D.data(a0)[1],add(O,mul(b,t))))
                    e=combine(lift(expanded,lambda x:add(x,t)),
                          norm(add(add(O,mul(b,t)),t),add(O,mul(suc(b),t))),
                          lift(flip(base),lambda a:add(O,mul(a,t))))
                    f=lift(P.both(ek,el,add),lambda a:add(a,mul(b,mul(w,v))))
                    r=add(mul(b,q),add(i,j))
                    g=trans(f,norm(D.data(f)[1],r))
                    bound=right(flip(expanded),le_le(D.factor(pb,t),
                          right(pa(3,mul(b,t),O),D.in_sum(mul(b,t),O))))
                    small=le_le(D.factor(pb,q),le_le(D.in_sum(mul(b,q),add(i,j)),same_le(flip(g))))
                    whole=rank(A,b,add(i,j),p)
                    inner=-W.expr[-whole][2]
                    body=-W.expr[-sub(-W.expr[-W.expr[inner][2]][2],V(280),t)][2]
                    item=give(body,q,D.bounded_succ(le_le(small,bound)),g)
                    return pair(dy,give(inner,t,D.bounded_succ(bound),pair(e,item)))
                return get(rest2,l,finish)
            return get(rest,k,got)
        return get(proj(right0,1),v,second)
    result=get(proj(left0,1),w,first)
    return gens([A,b,i,j,x,y],intros([pb.f,base.f,left0.f,right0.f],result))


def power_one():
    Z,O=W.Z,W.O
    A,b=vs(1961,2)
    th=rank(A,b,O,A)
    dy,inside=split(hyp(th))
    dy=hyp(dy.f)
    pos=proj(dy,0)
    eq=combine(lift(flip(pa(10,A)),lambda a:add(a,O)),pa(3,mul(A,O),O))
    other=combine(flip(pa(1,O)),pa(3,O,Z),lift(flip(pa(9,b)),lambda a:add(a,O)))
    inner=Bex(V(281),suc(A),EQ(O,add(mul(b,V(281)),O)))
    data=give(inner,Z,at(D.zgt,A),other)
    entry=give(inside.f,O,D.bounded_succ(use(pa(7,A),pos)),pair(eq,data))
    return gens([A,b],intro(dy.f,pair(hyp(dy.f),entry)))


def plus_power():
    # 2^(2^9) equals a 512-fold doubling of 1.
    O=W.O
    eq=refl(twice(O))
    k=1
    for _ in range(9):
        a=doublings(O,k)
        p=pa(10,a)
        for j in range(k):
            z=doublings(O,j)
            p=trans(pa(14,a,z,z),lift(p,twice))
        eq=trans(lift(eq,lambda v:mul(v,v)),p)
        k*=2
    return eq


def enlarge(h,B,U,m,depth):
    Z,O=W.Z,W.O
    square=reuse.copy('capacity/square')
    fr=[]
    a0=at(square,h,B,U,m)
    for _ in range(4):
        cond=-W.expr[a0.f][1]
        fr.append(hyp(cond))
        a0=use(a0,fr[-1])
    hs=[p.f for p in fr]
    low=D.H(flip(fr[1]),D.L(trans(pa(3,Z,O),pa(1,O)),add_lt(le_lt(pa(5,h),fr[0]),O)))
    two=use(at(D.DISC,O,B),low)
    from leanless.scale import raise_squares
    extra=left(plus_power(),raise_squares(two,9))
    K=doublings(O,512)
    bound=D.discard(h,m,fr[0])
    h2=right(flip(fr[1]),D.add_r(bound,O))
    for k in range(10+depth):
        pb=proj(fr[2],0)
        if k<9:
            h2=le_le(h2,D.factor(pb,B))
        if k==9:
            twoB=left(trans(pa(12,twice(O),B),trans(pa(14,B,O,O),lift(pa(10,B),twice))),
                       D.times_r(two,pb))
            sum0=le_le(plus_bounds(h2,extra),twoB)
            norm,_,_=setup_normal([K])
            shifted=left(norm(add(suc(suc(h)),K),suc(suc(add(h,K)))),sum0)
        if k<9:two=le_le(two,D.factor(pb,B))
        if k>=10:
            upper=lt_trans(D.mul_lt(upper,pos),D.mul_l(pb,upper))
            pos=D.L(pa(9,D.data(pos)[1]),D.mul_l(pos,pos))
        fr=split(law(square,h,B,U,m,*fr),4)
        B,U,m=mul(B,B),mul(U,U),add(mul(B,m),m)
        if k==9:
            first=lt_le(at(D.gt,suc(add(h,K))),right(fr[1],shifted))
            hm=lt_le(at(D.gt,add(h,K)),D.from_succ(suc(add(h,K)),m,first))
            upper=lt_trans(hm,D.H(flip(fr[1]),at(D.gt,m)))
            pos=le_lt(pa(5,h),add_pos_left(h,positive(K)))
        elif k>9:
            oldb=W.expr[m][2]
            hm=lt_le(hm,right(pa(3,oldb,W.expr[m][1]),D.in_sum(oldb,W.expr[m][1])))
    shift=addition()
    pm=le_lt(pa(5,h),fr[0])
    rank0=law(power_one(),B,m,fr[2])
    z,i=B,O
    for _ in range(512):
        rank0=law(shift,B,m,i,i,z,z,pm,fr[1],rank0,rank0)
        i,z=twice(i),mul(z,z)
    t,y=vs(1965,2)
    result=Bex(V(282),suc(mul(U,z)),rank(B,m,add(h,K),V(282)))
    def scale(lt,data):
        rz=law(shift,B,m,h,K,t,z,pm,fr[1],data,rank0)
        fits=D.bounded_succ(D.times_r(D.from_succ(t,U,lt),proj(proj(rank0,0),0)))
        return give(result,mul(t,z),fits,rz)
    rank1=get(fr[3],t,scale)
    one=le_lt(pa(5,add(h,K)),hm)
    high=D.H(flip(fr[1]),D.L(trans(pa(3,Z,O),pa(1,O)),add_lt(one,O)))
    return hs,[add(h,K),B,mul(U,z),m],[hm,fr[1],fr[2],rank1,high,le_lt(pa(5,h),add_pos_left(h,positive(K))),
        D.L(flip(pa(10,squares(add(h,K),depth))),upper)]


def positive(t):
    return twice_pos(positive(W.expr[t][1])) if t!=W.O else pa(6)
