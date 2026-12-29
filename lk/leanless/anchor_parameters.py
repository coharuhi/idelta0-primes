"""Existence of all sizes for the one-list interval application in the
original short tape frame. Only the arithmetic log is temporarily abstract.
"""
from common import *
from leanless import anchor_room as room, decay as db
from leanless.scale import doublings as dbl,squares as sq,increase,mul_le
from leanless.tiny import vs,some
from leanless.rel import setup_log
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import reuse
import sys


def dy_double(x,dy):
    return rw(norm(mul(twice(O),x),twice(x)),f.dy,law(product,twice(O),two,x,dy))


def width(w,pw):
    # For every positive integer a there is a dyadic v in [a,2a].
    i,v=vs(2420,2)
    def target(a):
        return Bex(v,suc(twice(a)),AND(f.dy(v),LE(a,v)))
    def prop(i):return IF(LT(Z,i),target(i))
    begin=intro(LT(Z,Z),absurd(hyp(LT(Z,Z)),pa(15,Z),target(Z)))
    def step(eq):
        small=D.bounded_succ(D.in_sum(O,O))
        unit=give(target(O),O,small,pair(one,pa(15,O)))
        return rw(combine(flip(pa(1,O)),pa(3,O,Z),lift(eq,suc)),target,unit)
    def positive(pi):
        def got(lv,data):
            dy,lo=split(data)
            def same(lt):
                big=le_le(f.last(lv),plus_bounds(weak_lt(at(D.gt,i)),weak_lt(at(D.gt,i))))
                return give(target(suc(i)),v,D.bounded_succ(big),pair(dy,f.disc(lt)))
            def double(eq):
                lo=f.disc(add_pos_left(i,pi))
                big=plus_bounds(weak_lt(at(D.gt,i)),weak_lt(at(D.gt,i)))
                return give(target(suc(i)),twice(i),D.bounded_succ(big),
                         pair(dy_double(i,rw(flip(eq),f.dy,dy)),lo))
            return with_le(lo,same,double)
        return get(use(hyp(prop(i)),pi),v,got)
    advance=intro(LT(Z,suc(i)),caseZero(i,step,positive))
    return use(at(induction(i,prop(i),begin,advance),w),pw)


def extend(P0,dP,lP,w,v,limit,large,X,px,lx):
    # From 2^w grow to 2^v, preserving the exact factor.
    i,a,c=vs(2430,3)
    pP=proj(dP,0)
    def goal(i):
        return some([(a,X),(c,X)],conj(f.dy(a),R(a,i),LT(Z,c),EQ(a,mul(P0,c))))
    def claim(i):return chain(LE(w,i),LE(i,v),goal(i))
    def put(j,t,dt,lt,u,pu,eq,hi):
        small=f.log_smaller(proj(dt,0),px,lt,lx,le_lt(hi,large))
        factor=le_lt(right(flip(eq),D.factor(pP,u)),small)
        return f.emit_witness(goal(j),t,small,u,factor,pack(dt,lt,pu,eq))
    base=put(w,P0,dP,lP,O,pa(6),flip(pa(10,P0)),limit)
    low=LE(w,Z)
    init=intros([low,LE(Z,v)],with_le(hyp(low),lambda lt:absurd(lt,pa(5,w),goal(Z)),lambda eq:rw(eq,goal,base)))
    upper=hyp(LE(suc(i),v))
    lower=hyp(LE(w,suc(i)))
    def old(lt):
        used=apply(hyp(claim(i)),f.last(lt),weak_lt(lt_le(at(D.gt,i),upper)))
        def got(la,lc,data):
            dt,lt,pc,eq=split(data,4)
            return put(suc(i),twice(a),dy_double(a,dt),proj(law(lg.step,a,i,lt),0),twice(c),twice_pos(pc),
                trans(lift(eq,twice),flip(pa(14,P0,c,c))),upper)
        return wrap_ex(used,[a,c],got)
    step=intros([lower.f,upper.f],with_le(lower,old,lambda eq:rw(eq,goal,base)))
    return apply(at(induction(i,claim(i),init,step),v),limit,pa(15,v))


def build():
    h,B,U,m=header=vs(2440,4)
    n,c=vs(2444,2)
    X,L,j,v,P0,p,W0,A,E=variables=vs(2446,9)
    H=add(h,dbl(O,512))
    Y=sq(X,12)
    z=suc(L)
    u=dbl(z,7)
    w=add(u,dbl(u,3))
    b=add(add(twice(suc(j)),suc(j)),suc(twice(v)))
    r=mul(sq(H,9),sq(H,1))
    M=mul(sq(P0,1),twice(sq(p,1)))
    old=apply(reuse.copy('narrow/rank_logs'),*map(hyp,lg.log_axioms()))
    price=apply(reuse.copy('narrow/anchor_logs'),*map(hyp,lg.log_axioms()))
    start=at(old,*header)
    conditions=[]
    for _ in range(4):
        cond=hyp(-W.expr[start.f][1])
        start=use(start,cond)
        conditions.append(cond)
    given=[hyp(t) for t in (LT(Z,n),LE(n,sq(H,42)),LE(c,sq(H,9)))]
    pn,domain,precision=given
    span=dbl(O,256)
    high=pa(15,span)
    for i in range(256,512):
        a=dbl(O,i)
        high=le_le(high,D.in_sum(a,a))
    high=le_le(high,right(pa(3,dbl(O,512),h),D.in_sum(dbl(O,512),h)))
    ph=lt_le(db.positive_double(O,pa(6),256),high)
    def end(*ps):
        flag=pack(*ps)
        return flag
    def at_X(lX,real):
        px,lx=split(real)
        def done_L(lL,raw):
            lh=proj(raw,0)
            pz=at(D.zgt,L)
            pu=db.positive_double(z,pz,7)
            pw=lt_le(pu,D.in_sum(u,dbl(u,3)))
            def at_j(lj,rawj):
                ln=proj(rawj,0)
                def choose(lv,data):
                    dv,lim=split(data)
                    vt=f.last(lv)
                    def high_power(y,py,ly,above):
                        _,adjust,derive0=setup_normal([u])
                        bud=derive0(suc(twice(w)),dbl(u,5),P.scale(num(13),pa(5,u)),use(pa(7,u),pu))
                        large=le_lt(vt,lt_le(f.last_strict(bud),le_le(increase(f.disc(lL),12),above)))
                        ps=f.powers(product,one,two,Y,py,w,ly,le_lt(lim,large))
                        def scale(lP,part):
                            dp,lp=split(part)
                            interval=extend(P0,dp,lp,w,v,lim,large,Y,py,ly)
                            a=V(2460)
                            def field(lpp,la,frame):
                                field0,fp,pa0,eq=split(frame,4)
                                pp=proj(field0,0)
                                rows=twice(mul(a,p))
                                pw0=twice_pos(f.prod(pa0,pp))
                                ident=combine(pa(14,P0,mul(a,p),mul(a,p)),
                                  lift(flip(pa(11,P0,a,p)),twice),lift(flip(eq),lambda t:twice(mul(t,p))))
                                def pos(d):
                                    pos=ph
                                    for _ in range(d):pos=f.prod(pos,pos)
                                    return pos
                                pr=f.prod(pos(9),pos(1))
                                def divide(quot,rem,lq,lr,division):
                                    pay,upper=D.under(r,M,pr,quot,rem,lr,division)
                                    facts=law(price,H,L,n,j,c,P0,p,v,quot,ph,lh,high,pn,ln,domain,precision,
                                                   proj(dp,0),lp,pp,fp,vt,pay)
                                    saved,desc,risk,credit,pm,cap=split(facts,6)
                                    fit=lt_le(at(D.gt,b),le_le(D.in_sum(suc(b),O),D.in_sum(suc(suc(b)),O)))
                                    size=lt_trans(lt_le(fit,D.factor(at(D.zgt,suc(suc(b))),suc(suc(suc(b))))),saved)
                                    advice=f.powers(product,one,two,X,px,b,lx,size)
                                    def use_A(lA,full):
                                        da,ba=split(full)
                                        risk0=D.L(distribute_right(b,b,sq(r,1)),risk)
                                        flags=end(px,lx,lh,ln,dv,lim,vt,dp,lp,field0,fp,pw0,ident,da,ba,
                                                  pay,upper,saved,desc,risk0,credit,pm,cap)
                                        bound=twice(mul(Y,Y))
                                        budget=D.bounded_succ(mul_le(weak_lt(la),weak_lt(lpp)))
                                        length=D.bounded_succ(plus_bounds(f.last(budget),f.last(budget)))
                                        args=[(X,lX),(L,lL),(j,lj),(v,lv),(P0,lP),(p,lpp),(rows,length),(A,lA),(quot,lq)]
                                        # Abstract the row factor and quotient by first making
                                        # existential statements at their concrete witnesses.
                                        alt=pack(*split(flags,23)[:11],hyp(LT(Z,W0)),hyp(EQ(mul(P0,W0),twice(sq(p,1)))),*split(flags,23)[13:])
                                        template=sub(alt.f,quot,E)
                                        bounds=[twice(mul(U,sq(twice(O),512))),H,n,suc(twice(w)),Y,Y,suc(bound),X,suc(M)]
                                        goal=some(list(zip(variables,bounds)),template)
                                        return intro_exists(goal,args,flags)
                                    return get(advice,A,use_A)
                                return f.divide(M,r,pr,divide)
                            return wrap_ex(interval,[p,a],field)
                        return get(ps,P0,scale)
                    return room.lowerpower(X,px,lx,12,high_power)
                return get(width(w,pw),v,choose)
            return get(law(lg.total,n,pn),j,at_j)
        return get(law(lg.total,H,ph),L,done_L)
    out=get(start,X,at_X)
    return f.close([*header,n,c],[*conditions,*given],out)


def main():
    global lg,f,O,Z,norm,adj,derive,num,product,one,two
    lg=setup_log('anchor_parameters_logs')
    from leanless import space as f
    O,Z=W.O,W.Z
    norm,adj,derive=setup_normal()
    num=f.num
    for module in (db,room):
        for name in ('lg','f','O','Z','norm','adj','derive','num'):setattr(module,name,globals()[name])
    product=reuse.copy('capacity/product')
    one,two=f.small_power(O),f.small_power(twice(O))
    proof=build()
    W.finish(intros(lg.log_axioms(),proof))
    print('parameters',W.total_lines,len(W.expr),flush=True)


def link():
    from concrete import permutation,logarithm
    import inst as specialize
    setup('certs/narrow/anchor_parameters.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total=specialize.copy('log_total_full',EQ,permutation())
    laws=specialize.copy('log_rules_full',EQ,permutation())
    result=apply(specialize.copy('narrow/anchor_parameters_logs',logarithm()),total,laws)
    W.finish(pack(total,laws,result))
    print('linked',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1:link()
    else:main()
