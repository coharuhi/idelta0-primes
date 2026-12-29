"""Numerical budgets for a single factor of the shared interval sample."""
from common import *
from leanless.rel import setup_log
from leanless.tiny import vs
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import sys

# The default values reproduce the original scale certificate. The
# --short run needs K <= H^(2^9), so H <= r^16 gives K <= r^(2^13).
# Two more squarings cover the products in credit().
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
        bound=enough(u,r,pr,K,lr,large)
        def raise0(x,px,lx,upper,h):
            if h==POWER:
                small=lg.monotone(py,px,ly,lx,room)
                return le_lt(le_le(small,weak_lt(at(D.gt,D.data(lx)[1]))),le_lt(upper,bound))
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


def dimensions(u,r,large):
    # Write r = u + 1 and use the same u for sample size and test capacity.
    # Return h+2 <= r^4, M,C <= r^8, 2 <= r.
    ident,fix,derive0=setup_normal([r])
    p=at(D.zgt,u)
    r2=mul(r,r)
    r3=mul(r2,r)
    r4=mul(r2,r2)
    r5=mul(r4,r)
    r8=mul(r4,r4)
    one=use(pa(7,r),p)
    r12=D.factor(p,r)
    r23=right(pa(12,r,r2),D.factor(p,r2))
    r34=fix(D.factor(p,r3),r3,r4)
    r13=le_le(r12,r23)
    small=large
    for j in reversed(range(1,BITS)):
        x=doublings(O,j)
        small=le_le(twice_small(x),small)
        if j==4:floor=small
    first=fix(floor,f.num(16),r)
    major=lambda n:derive0(f.num(n),r,first,pa(5,f.num(16-n)))
    M=mul(r,twice(r2))
    C=mul(M,suc(suc(r)))
    h=add(add(M,mul(r,suc(r))),suc(suc(twice(M))))
    cap=suc(suc(h))
    low=le_le(one,r13)
    e=derive0(cap,mul(r3,f.num(12)),r23,r13,*[low]*4)
    cost=le_le(e,fix(P.scale(r3,major(12)),mul(r3,f.num(12)),r4))
    c0=derive0(C,mul(r4,f.num(6)),*[r34]*4)
    c5=le_le(c0,P.scale(r4,major(6)))
    c8=le_le(c5,fix(D.factor(f.prod(p,f.prod(p,p)),r5),r5,r8))
    m8=le_le(right(pa(12,suc(suc(r)),M),D.factor(at(D.zgt,suc(r)),M)),c8)
    return cost,m8,c8,left(unpack2(O),small)


def credit(u,r,large,T,w,Vmax):
    pr=at(D.zgt,u)
    z=squares(r,POWER-2)
    cost,m8,c8,two=dimensions(u,r,large)
    x=r
    p=pr
    for depth in range(POWER):
        if depth==3:span=pa(15,x)
        if 3<=depth<POWER-2:span=le_le(span,D.factor(p,x))
        if depth==POWER-2:
            z2=D.factor(p,x)
            x2=le_le(two,le_le(D.factor(pr,r),le_le(D.factor(f.prod(pr,pr),mul(r,r)),D.factor(p4,squares(r,2)))))
            floor=le_le(x2,span)
            break
        x=mul(x,x)
        p=f.prod(p,p)
        if depth==1:p4=p
    def absolute(bd):
        y=D.data(bd)[1]
        return left(norm(mul(twice(O),y),twice(y)),mul_le(floor,bd))
    bound0=mul_le(absolute(T),absolute(w))
    # Arrange a=2w * 2T to agree with the order at the test interface.
    bound0=left(pa(12,twice(D.data(T)[1]),twice(D.data(w)[1])),bound0)
    bound1=mul_le(le_le(le_le(c8,span),z2),absolute(w))
    raw=mul_le(absolute(Vmax),le_le(le_le(m8,span),z2))
    t=D.data(Vmax)[1]
    bound2=left(distribute_right(t,t,D.data(m8)[1]),raw)
    return mul_le(cost,cost),bound0,bound1,bound2


def budget():
    available=growth()
    print('growth',W.total_lines,flush=True)
    u,X,T,w,Vmax,k=vs(1520,6)
    r=suc(u)
    large=hyp(LE(doublings(O,BITS),r))
    z=squares(r,POWER-2)
    high=hyp(LE(squares(r,3),k))
    tx,tw,tv=map(hyp,[LE(T,z),LE(w,z),LE(Vmax,z)])
    px,pT,pw,pv=map(f.yes,[X,T,w,Vmax])
    lx=hyp(R(X,k))
    cost,e0,e1,e2=credit(u,r,large,tx,tw,tv)
    room=le_le(cost,high)
    a,b,c=[D.data(e)[1] for e in [e0,e1,e2]]
    pr=at(D.zgt,u)
    pM=f.prod(pr,twice_pos(f.prod(pr,pr)))
    pC=f.prod(pM,at(D.zgt,suc(r)))
    pa0=f.prod(twice_pos(pw),twice_pos(pT))
    pb=f.prod(pC,twice_pos(pw))
    pc=twice_pos(f.prod(pv,pM))
    def take(x,px,eq,fn):
        def read(j,lj,data):
            small=law(available,u,x,j,large,px,data,eq)
            return fn(j,lj,data,small)
        return lg.log_of(x,px,read)
    M=mul(r,twice(mul(r,r)))
    J=add(M,mul(r,suc(r)))
    h=add(J,suc(suc(twice(M))))
    low=weak_lt(at(D.gt,u))
    t0=right(pa(12,suc(r),r),D.factor(at(D.zgt,r),r))
    t1=right(pa(3,mul(r,suc(r)),M),D.in_sum(mul(r,suc(r)),M))
    side=le_le(low,le_le(t0,le_le(t1,D.in_sum(J,suc(suc(twice(M)))))))
    def build(alpha,la,ra,l0):
        def second(beta,lb,rb,l1):
            def third(gamma,lc,rc,l2):
                info=pack(ra,rb,rc,room,l0,lt_le(l1,side),lt_le(l2,side))
                return intro_exists(f.nest([(alpha,a),(beta,b),(gamma,c)],info.f),
                                    [(alpha,la),(beta,lb),(gamma,lc)],info)
            return take(c,pc,e2,third)
        return take(b,pb,e1,second)
    proof=take(a,pa0,e0,build)
    return f.close([u,X,T,w,Vmax,k],[large,high,px,pT,pw,pv,tx,tw,tv,lx],proof)


def up8(x,px):
    low=pa(15,x)
    v,p=x,px
    for _ in range(3):
        low=le_le(low,D.factor(p,v))
        p=f.prod(p,p)
        v=mul(v,v)
    return low


def raise_squares(p,n):
    for _ in range(n):p=mul_le(p,p)
    return p


def root(H,high,sharp=False):
    # First crossing of the eighth power threshold, via ordinary bounded induction.
    from leanless.tiny import ors,decide
    t,u=vs(1540,2)
    R0=doublings(O,BITS)
    def lo(r):return LE(R0,r)
    def ok(r):return LE(squares(r,3),H)
    def caps(r):
        bounds=[lo(r),ok(r),LE(H,squares(r,4))]
        if sharp:bounds.append(LE(H,squares(suc(r),3)))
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
            limit=D.from_succ(r,H,D.bounded_succ(le_le(up8(r,at(D.zgt,t)),upper)))
            l=lt_le(at(D.gt,t),limit)
            r2=le_le(D.plus_l(r,use(pa(7,r),at(D.zgt,t))),
                     left(norm(mul(r,two),twice(r)),P.scale(r,le_le(l2,small))))
            def huge(big):
                hh=le_le(weak_lt(big),raise_squares(r2,3))
                bounds=[small,upper,hh]
                if sharp:bounds.append(weak_lt(big))
                ok0=give(witness,t,l,pack(*bounds))
                return ors(ok0,ok(suc(r)),False)
            return decide(ok(suc(r)),lambda good:ors(good,witness),huge)
        return cases(old,done(hyp(ok(r))),ors(hyp(witness),ok(suc(r)),False))
    def equal(eq):
        return ors(rw(eq,ok,high),witness)
    step=intro(low.f,with_le(low,if_smaller,equal))
    reached=use(at(induction(t,I(t),initial,step),H),le_le(le_le(up8(R0,positive_double(O,pa(6),BITS)),high),weak_lt(at(D.gt,H))))
    impossible=le_le(up8(suc(H),at(D.zgt,H)),hyp(ok(suc(H))))
    return cases(reached,absurd(at(D.gt,H),impossible,witness),hyp(witness))


def full(sharp=False):
    lemma=budget()
    X,H,u,T,w,Vmax=vs(1530,6)
    R0=doublings(O,BITS)
    large=hyp(LE(squares(R0,3),H))
    px=f.yes(X)
    lx=hyp(R(X,H))
    r=suc(u)
    z=squares(H,POWER-6)
    PT,PW,PV=map(f.yes,[T,w,Vmax])
    t1,w1,v1=[hyp(LE(x,z)) for x in (T,w,Vmax)]
    def given(lu,data):
        low,high,room,*_=split(data,4 if sharp else 3)
        cap=raise_squares(room,POWER-6)
        result=law(lemma,u,X,T,w,Vmax,H,low,high,px,PT,PW,PV,le_le(t1,cap),le_le(w1,cap),le_le(v1,cap),lx)
        answer=pair(data,f.close([T,w,Vmax],[PT,PW,PV,t1,w1,v1],result))
        return give(Bex(u,H,answer.f),u,lu,answer)
    out=get(root(H,large,sharp),u,given)
    return f.close([X,H],[px,lx,large],out)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    short="--short" in sys.argv
    if short:BITS,POWER=32,15
    start()
    p=full(sharp=short)
    W.finish(intros(lg.log_axioms(),p))
