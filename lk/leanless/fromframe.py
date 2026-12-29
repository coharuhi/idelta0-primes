"""Put the thinning statement in the rank frame used by the wide calls."""
from common import *
from leanless.rel import setup_log
from leanless.tiny import vs
from leanless.clock import law
from leanless.scale import doublings,squares
from proof.library.large_normal import setup_normal
import polynomial as P
import reuse
import sys


def assumptions(h,B,U,m):
    v=V(282)
    return [LT(h,m),EQ(B,suc(m)),f.dy(B),Bex(v,suc(U),f.rank(B,m,h,v))]


def address(i,x):
    v=V(283)
    return AND(f.rank(B,m,i,x),Ball(v,x,-f.rank(B,m,i,v)))


def log_rank():
    small,base,dy,limit=map(hyp,conditions)
    pm=le_lt(pa(5,h),small)
    low=D.H(flip(base),D.L(norm(suc(Z),O),add_lt(pm,O)))
    pb=proj(dy,0)
    rules=law(reuse.copy('slots/ranks'),h,B,U,m,small,base,dy,limit)
    _,positions,_,spacing=split(rules,4)
    i,x,y,w,k=vs(1560,5)
    def goal(i,x):
        return Bex(k,x,AND(R(x,k),LE(i,k)))
    def I(i):
        return IF(LT(i,suc(h)),Ball(x,suc(U),IF(address(i,x),goal(i,x))))
    def close(i,p):
        return intro(LT(i,suc(h)),intro_all([(x,suc(U))],intro(address(i,x),p)))
    def pos(f):
        return proj(proj(proj(f,0),0),0)
    px=pos(hyp(address(Z,x)))
    initial=close(Z,lg.log_of(x,px,lambda j,l,g:give(goal(Z,x),j,l,pair(g,pa(5,j)))))
    li=law(D.pred,i,h,hyp(LT(suc(i),suc(h))))
    earlier=lt_trans(li,at(D.gt,h))
    was=use(hyp(I(i)),earlier)
    ax=hyp(address(suc(i),x))
    px=pos(ax)
    lx=hyp(LT(x,suc(U)))
    def prior(ly,ay):
        py=pos(ay)
        step=law(spacing,i,li,i,at(D.gt,i),y,ly,x,lx,ay,ax)
        def got(eq):
            zero=hyp(LE(w,Z))
            e=D.anti(zero,pa(5,w))
            none=combine(eq,lift(e,lambda q:mul(y,mul(B,q))),lift(pa(9,B),lambda t:mul(y,t)),pa(9,y))
            pw=prove_by_contra(zero.f,D.H(none,px),pa(15,Z))
            large=le_le(D.discard(O,B,low),right(pa(12,w,B),D.factor(pw,B)))
            big=right(flip(eq),left(norm(mul(y,twice(O)),twice(y)),D.times_l(py,large)))
            def oldlog(lj,r):
                logy,a=split(r)
                def newlog(j,lj0,g):
                    twicey=proj(law(lg.step,y,k,logy),0)
                    bound=lg.monotone(twice_pos(py),px,twicey,g,big)
                    ge=le_le(D.add_r(a,O),bound)
                    return give(goal(suc(i),x),j,lj0,pair(g,ge))
                return lg.log_of(x,px,newlog)
            return get(law(was,y,ly,ay),k,oldlog)
        return unpack(step,w,got)
    nxt=close(suc(i),get(inst(positions,i,earlier),y,prior))
    full=law(induction(i,I(i),initial,nxt),h,at(D.gt,h))
    def last(lx,ax):
        px=pos(ax)
        xU=D.from_succ(x,U,lx)
        pu=lt_le(px,xU)
        def logx(lk,r):
            l1,bound=split(r)
            def got(j,lj,l2):
                size=le_le(bound,lg.monotone(px,pu,l1,l2,xU))
                return pair(pu,give(goal(h,U),j,lj,pair(l2,size)))
            return lg.log_of(U,pu,got)
        return get(law(full,x,lx,ax),k,logx)
    return get(inst(positions,h,at(D.gt,h)),x,last)


def pad(depth):
    # Construct one very large closed term by sharing, then certify its size.
    z,a,i=vs(1570,3)
    def big(x,k):
        return Ball(i,x,IF(R(x,i),LE(k,i)))
    pz=hyp(LT(Z,z))
    old=hyp(big(z,a))
    zz=mul(z,z)
    logzz=hyp(R(zz,i))
    def got(k,lk,lz):
        lower=law(old,k,lk,lz)
        step=lg.product_bounds(pz,pz,lz,lz,logzz)[0]
        return le_le(plus_bounds(lower,lower),step)
    claim=intro_all([(i,zz)],intro(logzz.f,lg.log_of(z,pz,got)))
    lemma=gens([z,a],intros([pz.f,old.f],pair(f.prod(pz,pz),claim)))
    two=twice(O)
    p=twice_pos(pa(6))
    lb=proj(law(lg.step,O,Z,lg.zero),0)
    log2=hyp(R(two,i))
    ge=same_le(combine(norm(O,suc(Z)),lg.same_log(two,p,lb,log2)))
    q=intro_all([(i,two)],intro(log2.f,ge))
    x,k=two,O
    for _ in range(depth):
        p,q=split(law(lemma,x,k,p,q))
        x,k=mul(x,x),twice(k)
        W.sub.cache_clear()
    return x,k,p,q


def room(depth):
    pu,actual=split(log_rank())
    print('rank',W.total_lines,flush=True)
    x,k,px,formula=pad(depth)
    print('padding',W.total_lines,flush=True)
    product=mul(U,x)
    proof=f.prod(pu,px)
    height=add(h,k)
    goal=twice(product)
    def p1(j,lj,lx):
        low=law(formula,j,lj,lx)
        u=V(1575)
        def p2(lu,info):
            lu0,hu=split(info)
            def p3(t,lt,lt0):
                estimate=lg.product_bounds(pu,px,lu0,lx,lt0)[0]
                left0=le_le(plus_bounds(hu,low),estimate)
                bigger=lt_le(at(D.gt,height),D.add_r(left0,O))
                top=proj(law(lg.step,product,t,lt0),0)
                data=f.powers(reuse.copy('capacity/product'),f.small_power(O),
                       f.small_power(twice(O)),goal,twice_pos(proof),height,top,bigger)
                v=V(1576)
                def done(lv,g):
                    pv=proj(proj(g,0),0)
                    return give(Bex(v,goal,AND(LT(Z,v),R(v,height))),v,lv,pair(pv,proj(g,1)))
                return get(data,v,done)
            return lg.log_of(product,proof,p3)
        return get(actual,u,p2)
    return lg.log_of(x,px,p1)


def build(depth):
    global lg,f,O,Z,h,B,U,m,conditions,norm
    lg=setup_log('rank_logs')
    from leanless import space as f
    O,Z=W.O,W.Z
    h,B,U,m=vs(1580,4)
    conditions=assumptions(h,B,U,m)
    norm,_,_=setup_normal()
    result=room(depth)
    W.finish(intros(lg.log_axioms(),gens([h,B,U,m],intros(conditions,result))))


def link(walk=False):
    from concrete import logarithm
    import inst as specialize
    setup('certs/narrow/frame_walk.lk' if walk else 'certs/narrow/frame_sample.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total,laws,package=split(reuse.copy('narrow/walk_factor' if walk else 'narrow/factor'),3)
    print('factor',W.total_lines,flush=True)
    raw=specialize.copy('narrow/rank_logs',logarithm())
    print('frame',W.total_lines,flush=True)
    rank=apply(raw,total,laws)
    height,base,U0,m0,X=vs(1580,5)
    frame=[]
    p=at(rank,height,base,U0,m0)
    for _ in range(4):
        cond=-W.expr[p.f][1]
        frame.append(cond)
        p=use(p,hyp(cond))
    small=doublings(W.O,64)
    fixed=squares(small,3)
    bottom=doublings(W.O,512)
    # Both terms are exactly 2^512. Derive the equality by commuting doubling
    # and squaring, without converting either term to a unary numeral.
    def product(k,l):
        a,b=doublings(W.O,k),doublings(W.O,l)
        eq=pa(10,a)
        for j in range(l):
            z=doublings(W.O,j)
            eq=trans(pa(14,a,z,z),lift(eq,twice))
        return eq
    eq=refl(small)
    k=64
    for _ in range(3):
        q=lift(eq,lambda v:mul(v,v))
        eq=trans(q,product(k,k))
        k*=2
    n=add(height,bottom)
    enough=le_le(same_le(eq),right(pa(3,bottom,height),D.in_sum(bottom,height)))
    bound=twice(mul(U0,squares(twice(W.O),512)))
    def supply(lx,g):
        px,logx=split(g)
        out=law(package,X,n,px,logx,enough)
        return give(Bex(X,bound,out.f),X,lx,out)
    result=get(p,X,supply)
    W.finish(gens([height,base,U0,m0],intros(frame,result)))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1 and sys.argv[1] in ('link','walk'):link(sys.argv[1]=='walk')
    else:build(int(sys.argv[1]) if len(sys.argv)>1 else 512)
