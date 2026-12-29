"""Numerical budgets for a single factor of the shared interval sample."""
from common import *
from leanless.rel import setup_log
from leanless.tiny import vs
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import sys

# H^(3*2^(LEVELS_LOG-2)) fits in h^(2^LEVELS_LOG) by the fourth-root choice.
LEVELS_LOG=7
BITS,POWER=64,52


def scale2(x):
    return mul(x,twice(W.O))
def unpack2(x):
    return trans(pa(14,x,W.O,W.O),lift(pa(10,x),twice))
def twice_small(x):
    return right(flip(unpack2(x)),D.in_sum(x,x))
def doublings(x,d):
    for _ in range(d):x=scale2(x)
    return x


def squares(x,d):
    for _ in range(d):x=mul(x,x)
    return x


def increase(p,d):
    for _ in range(d):p=D.times_r(p,twice_pos(pa(6)))
    return p


def small_log(j):
    if j==1:return lg.zero
    return proj(law(lg.step,f.num(j//2),f.num((j//2).bit_length()-1),small_log(j//2)),j%2)


def grow_digit(exponent,q):
    # Starting at 1, each next numeral is exactly twice the previous term.
    x=O
    p=pa(6)
    by=[(x,p,q)]
    for _ in range(exponent):
        q=proj(law(lg.step,x,D.data(q)[1],q),0)
        q=rw(flip(unpack2(x)),lambda t:R(t,D.data(q)[1]),q)
        x,p=scale2(x),H(flip(unpack2(x)),twice_pos(p))
        by.append((x,p,q))
    return by


def pad(n):return suc(n)


def enough(u,r,pr,K,lr,large):
    # Output 2^POWER (K+1)<u. K is floor log_2 r, r=u+1.
    table=grow_digit(BITS,lg.zero)
    z,pz,lz=table[BITS]
    lower=lg.monotone(pz,pr,lz,lr,large)
    k0=D.data(lz)[1]
    # Log 1=0, so k0 is succ iterated BITS times on 0, not on 1.
    base=f.num(BITS)
    eq=norm(k0,base)
    base_le=left(eq,lower)
    n,v,t=vs(1500,3)
    p2r=twice_pos(pr)
    l2r=proj(law(lg.step,r,K,lr),0)
    def target(j):
        return Bex(v,twice(r),AND(R(v,j),LE(doublings(suc(j),POWER+2),v)))
    def I(j):
        return chain(LE(base,j),LE(j,K),target(j))
    def put(j,x,px,logx,credit,fit):
        bound=f.log_smaller(px,p2r,logx,l2r,D.bounded_succ(fit))
        return give(target(j),x,bound,pair(logx,credit))
    # Compare BITS+1 to the next power of two by elementary log steps.
    def literal(j):
        if j==1:return O,pa(6),lg.zero
        v0,p0,l0=literal(j//2)
        q=proj(law(lg.step,v0,D.data(l0)[1],l0),j%2)
        if j%2:return suc(twice(v0)),at(D.zgt,twice(v0)),q
        return twice(v0),twice_pos(p0),q
    a,pa0,la=literal(BITS+1)
    a0,n0=D.data(la)
    width=BITS.bit_length()
    _,positive,log_end=table[width]
    levels=D.data(log_end)[1]
    compare=f.log_smaller(pa0,positive,la,log_end,at(D.gt,n0))
    assert levels==suc(n0)
    step0=weak_lt(L(norm(a,suc(base)),compare))
    for j in range(width,BITS-POWER-2):step0=le_le(step0,twice_small(table[j][0]))
    credit0=increase(step0,POWER+2)
    started=put(base,z,pz,rw(eq,lambda i:R(z,i),lz),credit0,base_le)
    init=intros([LE(base,Z),LE(Z,K)],absurd(lt_le(at(D.zgt,f.num(BITS-1)),hyp(LE(base,Z))),pa(15,Z),target(Z)))
    low=hyp(LE(base,suc(n)))
    high=hyp(LE(suc(n),K))
    earlier=weak_lt(lt_le(at(D.gt,n),high))
    def advance(lt):
        available=law(hyp(I(n)),D.from_succ(base,n,lt),earlier)
        def got(_,data):
            lv,prior=split(data)
            # v>0 by the explicit numerical lower bound.
            pv=at(D.zgt,n)
            pv=positive_double(suc(n),pv,POWER+2)
            pv=lt_le(pv,prior)
            credit=increase(D.plus_l(suc(n),use(pa(7,suc(n)),at(D.zgt,n))),POWER+2)
            z=suc(n)
            move=refl(twice(z))
            for _ in range(POWER+2):
                move=combine(lift(move,scale2),distribute_right(z,z,twice(O)))
                z=scale2(z)
            c=le_le(right(move,credit),plus_bounds(prior,prior))
            return put(suc(n),twice(v),twice_pos(pv),proj(law(lg.step,v,n,lv),0),c,high)
        return get(available,v,got)
    nxt=intros([low.f,high.f],with_le(low,advance,lambda e:rw(e,target,started)))
    last=law(induction(n,I(n),init,nxt),K,base_le,pa(15,K))
    def conclude(lt,d0):
        bound=le_lt(proj(d0,1),lt)
        x=doublings(suc(K),POWER)
        y=twice(x)
        bound=L(combine(unpack2(scale2(x)),lift(unpack2(x),twice)),bound)
        assert bound.f==LT(twice(y),twice(r))
        gr=prove_by_contra(LE(r,y),bound,plus_bounds(hyp(LE(r,y)),hyp(LE(r,y))))
        return lt_le(add_pos_left(x,positive_double(suc(K),at(D.zgt,K),POWER)),D.from_succ(y,u,gr))
    return get(last,t,conclude)


def positive_double(x,p,n):
    for _ in range(n):p=H(flip(unpack2(D.data(p)[1])),twice_pos(p))
    return p


def start():
    global lg,f,O,Z,norm,adj,derive
    lg=setup_log('scale_logs')
    from leanless import space as f
    O,Z=W.O,W.Z
    norm,adj,derive=setup_normal()


def test():
    start()
    u,K=vs(1510,2)
    r=suc(u)
    large=hyp(LE(doublings(O,BITS),r))
    lr=hyp(R(r,K))
    e=enough(u,r,at(D.zgt,u),K,lr,large)
    W.finish(intros(lg.log_axioms(),gens([u,K],intros([large.f,lr.f],e))))


def growth():
    # If r>=2^BITS and 0<y<=r^(2^POWER) then floor(log_2 y) < r-1.
    u,y,j=vs(1510,3)
    r=suc(u)
    large=hyp(LE(doublings(O,BITS),r))
    py=hyp(LT(Z,y))
    ly=hyp(R(y,j))
    room=hyp(LE(y,squares(r,POWER)))
    pr=at(D.zgt,u)
    def with_log(K,_,lr):
        global POWER
        power0=POWER
        POWER=power0+5
        bound=enough(u,r,pr,K,lr,large)
        POWER=power0
        def raise0(x,px,lx,upper,h):
            if h==POWER:
                small=lg.monotone(py,px,ly,lx,room)
                limit=le_le(D.add_r(small,O),upper)
                return le_lt(increase(limit,5),bound)
            xx=mul(x,x)
            pxx=f.prod(px,px)
            def got(z,_,lxx):
                lim=lg.product_bounds(px,px,lx,lx,lxx)[1]
                time=D.data(lx)[1]
                bound0=right(norm(suc(suc(twice(time))),twice(suc(time))),D.add_r(lim,O))
                return raise0(xx,pxx,lxx,le_le(bound0,right(flip(unpack2(D.data(upper)[0])),plus_bounds(upper,upper))),h+1)
            return lg.log_of(xx,pxx,got)
        return raise0(r,pr,lr,pa(15,suc(K)),0)
    proof=lg.log_of(r,pr,with_log)
    return gens([u,y,j],intros([large.f,py.f,ly.f,room.f],proof))


def growth_test():
    start()
    p=growth()
    W.finish(intros(lg.log_axioms(),p))


def mul_le(p,q):
    b,a=D.data(p)
    d,c=D.data(q)
    return le_le(P.scale(a,q),left(pa(12,d,a),right(pa(12,d,b),P.scale(d,p))))


def up4(x,px):
    low=pa(15,x)
    v,p=x,px
    for _ in range(2):
        low=le_le(low,D.factor(p,v))
        p=f.prod(p,p)
        v=mul(v,v)
    return low


def raise_squares(p,n):
    for _ in range(n):p=mul_le(p,p)
    return p


def root(H,high,sharp=False):
    # First crossing of the fourth power threshold, via ordinary bounded induction.
    from leanless.tiny import ors,decide
    t,u=vs(1540,2)
    R0=doublings(O,BITS)
    def lo(r):return LE(R0,r)
    def ok(r):return LE(squares(r,2),H)
    def caps(r):
        bounds=[lo(r),ok(r),LE(H,squares(r,3))]
        if sharp:bounds.append(LE(H,squares(suc(r),2)))
        return conj(*bounds)
    witness=Bex(u,H,caps(suc(u)))
    def pred(r):return OR(ok(r),witness)
    def I(x):return IF(lo(suc(x)),pred(suc(x)))
    two=twice(O)
    l2=same_le(flip(unpack2(O)))
    for k in range(1,BITS):
        v=doublings(O,k)
        l2=le_le(l2,twice_small(v))
    wrong=le_le(l2,hyp(lo(suc(Z))))
    base0=absurd(D.L(norm(O,suc(Z)),at(D.gt,O)),wrong,pred(suc(Z)))
    initial=intro(lo(suc(Z)),base0)
    r=suc(t)
    low=hyp(lo(suc(r)))
    def if_smaller(lt):
        small=D.from_succ(R0,r,lt)
        old=use(hyp(I(t)),small)
        def done(upper):
            limit=D.from_succ(r,H,D.bounded_succ(le_le(up4(r,at(D.zgt,t)),upper)))
            l=lt_le(at(D.gt,t),limit)
            r2=le_le(D.plus_l(r,use(pa(7,r),at(D.zgt,t))),
                     left(norm(mul(r,two),twice(r)),P.scale(r,le_le(l2,small))))
            def huge(big):
                hh=le_le(weak_lt(big),raise_squares(r2,2))
                bounds=[small,upper,hh]
                if sharp:bounds.append(weak_lt(big))
                ok0=give(witness,t,l,pack(*bounds))
                return ors(ok0,ok(suc(r)),False)
            return decide(ok(suc(r)),lambda good:ors(good,witness),huge)
        return cases(old,done(hyp(ok(r))),ors(hyp(witness),ok(suc(r)),False))
    def equal(eq):
        return ors(rw(eq,ok,high),witness)
    step=intro(low.f,with_le(low,if_smaller,equal))
    reached=use(at(induction(t,I(t),initial,step),H),le_le(le_le(up4(R0,positive_double(O,pa(6),BITS)),high),weak_lt(at(D.gt,H))))
    impossible=le_le(up4(suc(H),at(D.zgt,H)),hyp(ok(suc(H))))
    return cases(reached,absurd(at(D.gt,H),impossible,witness),hyp(witness))



def frame():
    # Build exactly the space needed by the tape primitive.  Log B is
    # floor(log y)+1, while the tape has h+1 places, independently.
    X,H0,h,y,j=vs(1620,5)
    agree=[LT(Z,X),R(X,H0),LT(Z,y),R(y,j),LE(suc(h),y),
            LE(mul(suc(suc(j)),suc(h)),H0)]
    px,lx,py,ly,ample,room=map(hyp,agree)
    a=suc(j)
    s=suc(a)
    up=lt_le(at(D.gt,a),le_le(right(pa(12,suc(h),s),D.factor(at(D.zgt,h),s)),room))
    import reuse
    dyprod=reuse.copy('capacity/product')
    one,two=f.small_power(O),f.small_power(f.two)
    def radix(A,lt,g0):
        da,la=split(g0)
        high=f.log_smaller(py,proj(da,0),ly,la,at(D.gt,j))
        def predecessor(m,lm,raw):
            base=trans(raw,pa(3,O,m))
            big=f.law(D.pred,h,m,H(base,le_lt(ample,high)))
            rk=cut(big,f.make_rank(A,m,h,X,base,da,la,px,lx,room,dyprod,one))
            data=pack(big,base,da,rk,high)
            return intro_exists(f.nest([(A,X),(m,suc(A))],data.f),[(A,lt),(m,lm)],data)
        return f.gap_value(f.le1(proj(da,0)),predecessor)
    info=f.many_get(f.powers(dyprod,one,two,X,px,a,lx,up),1,radix)
    return gens([X,H0,h,y,j],intros(agree,info))


def triple(x):return mul(x,mul(x,x))


def product3(p):return mul_le(p,mul_le(p,p))


def cube_square(a):
    b=mul(a,a)
    return D.combine(pa(11,a,a,mul(b,b)),
                     lift(flip(pa(11,a,b,b)),lambda v:mul(a,v)),
                     lift(pa(12,a,b),lambda v:mul(a,mul(v,b))),
                     lift(pa(11,b,a,b),lambda v:mul(a,v)),
                     flip(pa(11,a,b,mul(a,b))))


def make():
    clock=frame()
    print('independent radix',W.total_lines,flush=True)
    lemma=growth()
    print('growth',W.total_lines,flush=True)
    X,k,u,j,A,m,h0=vs(1630,7)
    high0=doublings(O,BITS)
    px=f.yes(X)
    lx=hyp(R(X,k))
    high=hyp(LE(squares(high0,3),k))
    pbase=positive_double(O,pa(6),BITS)
    pbase2=f.prod(pbase,pbase)
    pbase4=f.prod(pbase2,pbase2)
    high4=le_le(D.factor(pbase4,squares(high0,2)),high)
    def witness(lu,info):
        big,lower,cap,near=split(info,4)
        r=suc(u)
        b=suc(r)
        h=triple(b)
        pr=at(D.zgt,u)
        p2=f.prod(pr,pr)
        pk=lt_le(f.prod(p2,p2),lower)
        K=squares(k,9)
        y=squares(k,10)
        py=pk
        for _ in range(10):py=f.prod(py,py)
        def place(i,li,ly):
            width=law(lemma,u,y,i,big,py,ly,raise_squares(cap,10))
            # (j+2)*16 <= (j+1)*32 < u < r
            a1=right(flip(unpack2(suc(i))),D.plus_l(suc(i),use(pa(7,suc(i)),at(D.zgt,i))))
            small=lt_trans(le_lt(increase(a1,4),width),at(D.gt,u))
            # h=(r+1)^3, so h+1 <= 16 r^3
            twiceb=D.plus_l(r,use(pa(7,r),pr))
            highh=product3(twiceb)
            ph=at(D.zgt,r)
            hpos=f.prod(ph,f.prod(ph,ph))
            lim=le_le(D.plus_l(h,use(pa(7,h),hpos)),plus_bounds(highh,highh))
            room0=mul_le(pa(15,suc(suc(i))),lim)
            r3=triple(r)
            level=P.scale(r3,weak_lt(small))
            leftend=mul(suc(suc(i)),twice(triple(twice(r))))
            calculated=left(norm(mul(r3,doublings(suc(suc(i)),4)),leftend),level)
            span=le_le(room0,le_le(right(norm(mul(r3,r),squares(r,2)),calculated),lower))
            bounded=le_le(D.factor(at(D.zgt,suc(i)),suc(h)),span)
            strict=le_lt(pa(15,h),lt_le(at(D.gt,h),bounded))
            ky=pa(15,k)
            posk=pk
            v=k
            for _ in range(10):
                ky=le_le(ky,D.factor(posk,v))
                posk=f.prod(posk,posk)
                v=mul(v,v)
            out=law(clock,X,k,h,y,i,px,lx,py,ly,le_le(bounded,ky),span)
            # h^L >= k^(3L/4) where L = 2^LEVELS_LOG
            above=product3(raise_squares(near,LEVELS_LOG-2))
            eq=refl(h)
            for a0 in range(LEVELS_LOG):
                eq=trans(cube_square(squares(b,a0)),lift(eq,lambda v:mul(v,v)))
            reach=right(eq,above)
            # h^L k^512 <= k^1024 < A
            up=raise_squares(weak_lt(strict),LEVELS_LOG)
            v=squares(k,LEVELS_LOG)
            pk0=pk
            for _ in range(LEVELS_LOG):pk0=f.prod(pk0,pk0)
            for _ in range(LEVELS_LOG,9):
                up=le_le(up,D.factor(pk0,v))
                v=mul(v,v)
                pk0=f.prod(pk0,pk0)
            total=mul_le(up,pa(15,K))
            def conclude(lA,lm,data):
                ok,bname,binary,rank,yA=split(data,5)
                lim=le_lt(total,yA)
                one=le_lt(
                    le_le(use(pa(7,h),hpos),le_le(weak_lt(strict),ky)),yA)
                # Bind the height once, to avoid substituting its defining
                # term throughout the entire statement about the graph.
                payload=pack(ok,bname,binary,rank,hpos,one,lim,reach,weak_lt(strict))
                return intro_exists(f.nest([(A,X),(m,suc(A))],payload.f),[(A,lA),(m,lm)],payload)
            tail=wrap_ex(out,[A,m],conclude)
            # The abstract variable occurs at every height argument. Use
            # explicit templates instead of scanning for the cubic term.
            z=V(282)
            stated=conj(LT(h0,m),EQ(A,suc(m)),f.dy(A),
                      Bex(z,suc(X),f.rank(A,m,h0,z)),LT(Z,h0),LT(O,A),
                      LT(mul(squares(h0,LEVELS_LOG),K),A),LE(triple(squares(k,LEVELS_LOG-2)),squares(h0,LEVELS_LOG)),LE(h0,k))
            wanted=f.nest([(h0,k),(A,X),(m,suc(A))],stated)
            return give(wanted,h,strict,tail)
        return lg.log_of(y,py,place)
    value=get(root(k,high4,True),u,witness)
    return f.close([X,k],[px,lx,high],value)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    BITS,POWER=32,13
    start()
    p=make()
    W.finish(intros(lg.log_axioms(),p))
