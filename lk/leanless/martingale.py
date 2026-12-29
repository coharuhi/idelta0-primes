"""Dyadic widths for an integer-valued prediction game. All levels are numerical."""
from common import *
from leanless.tiny import vs, some, every, many, ors, decide
import leanless.tiny as Y
from leanless.curve import sq, F
import polynomial as P
from proof.library.large_normal import setup_normal
import inst as specialize
import reuse


def law(p,*args):
    for a in args:
        p=use(p,a) if isinstance(a,Fact) else at(p,a)
    return p


def diff(le,fn):
    y,x=D.data(le)
    d=V(892)
    goal=Bex(d,suc(y),EQ(add(x,d),y))
    def lt(h):
        return use(fact(IF(LT(x,y),goal),line('pa',4,x,y,d)),h)
    def eq(e):
        return give(goal,Z,at(D.zgt,y),trans(pa(1,x),e))
    return get(with_le(le,lt,eq),d,lambda _,e:fn(d,e))


def value(z,v):
    return mul(z,F(A,v))


def scaled(q,z):
    return Y.read(table,q,z)


def pos(proof):
    return use(at(D.pred,*D.data(proof)),proof)


def init():
    global h,rad,U,m,N,L,T,B,C,Z,O,b,s,a,A,J,table,pt,pa0,ps,JA,wtab,powers,rule,derive,norm,adj,curve,pp
    Y.setup_tiny('certs/narrow/martingale.lk',198)
    Z,O=W.Z,W.O
    h,rad,U,m,N,L,T=Y.params()
    B,C=V(198),Y.B
    b,J,table=vs(600,3)
    s=suc(b)
    a=suc(s)
    A=twice(sq(s))
    ps=at(D.zgt,b)
    pa0=twice_pos(D.L(pa(9,s),D.mul_l(ps,ps)))
    JA=hyp(LE(J,h))
    wtab=hyp(LT(table,Y.K))
    q,y,z=vs(603,3)
    powers=hyp(Ball(q,suc(J),Bex(z,C,AND(LT(Z,z),scaled(q,z)))))
    rule=hyp(every([(q,J),(y,C),(z,C)],chain(scaled(q,y),scaled(suc(q),z),EQ(z,twice(y)))))
    norm,adj,derive=setup_normal()
    curve=reuse.copy('narrow/curve')
    pp=derive(twice(s),A,*[pa(5,sq(b))]*2,*[pa(5,b)]*2)


def power_unique(q,lq,y,ly,r,z,lz,t):
    ind=lt_le(lq,D.add_r(JA,O))
    return Y.same(table,wtab,q,ind,y,Y.room(ly),z,Y.room(lz),r,t)


def quant(p,w):
    q,v,z=vs(606,3)
    return some([(q,suc(J)),(v,A),(z,C)],conj(EQ(p,add(mul(A,q),v)),scaled(q,z),EQ(w,value(z,v))))


def certify(p,w,q,lq,v,lv,z,lz,eq,scale):
    return intro_exists(quant(p,w),[(q,lq),(v,lv),(z,lz)],pack(eq,scale,refl(w)))


def location(p,q,v,lv,e):
    return D.under(A,p,pa0,q,v,lv,e)


def deterministic():
    p,w,d,u,l,y,v,r,z=vs(610,9)
    first,second=hyp(quant(p,w)),hyp(quant(p,d))
    def left0(lu,ll,ly,data):
        e,ry,ew=split(data,3)
        def right0(lv,lr,lz,data2):
            f,rz,ed=split(data2,3)
            uv=D.compare(pa0,u,v,*location(p,u,l,ll,e),*location(p,v,r,lr,f))
            lr0=cancel_left(combine(flip(e),f,lift(flip(uv),lambda t:add(mul(A,t),r))),l,r)
            yz=power_unique(u,lu,y,ly,ry,z,lz,rw(flip(uv),lambda t:scaled(t,z),rz))
            return combine(ew,lift(yz,lambda t:value(t,l)),lift(lr0,lambda t:value(z,t)),flip(ed))
        return wrap_ex(second,[v,r,z],right0)
    return gens([p,w,d],intros([first.f,second.f],wrap_ex(first,[u,l,y],left0)))


def split_bound(det):
    # The low phase is x = A*q+l. The high phase is x+2s. The parent phase is x+A+a.
    x,u,w,v,q,l,y,z,z2=vs(620,9)
    top=add(x,add(A,a))
    other=add(x,twice(s))
    fit=hyp(LT(top,mul(A,suc(J))))
    result=some([(u,C),(w,C)],conj(quant(x,u),quant(other,w),LE(add(u,w),v)))
    lv=hyp(LT(v,C))
    parent=hyp(quant(top,v))
    # The computed weights need not be < C outside reachable states.
    def output(q0,lq0,l0,ll0,y0,ly0,r0,ry0,eq0,
               q1,lq1,l1,ll1,y1,ly1,r1,ry1,eq1,
               q2,lq2,l2,ll2,y2,ly2,r2,ry2,eq2,estimate):
        us=[value(y0,l0),value(y1,l1),value(y2,l2)]
        qs=[certify(t,j,Q,lQ,f,lf,z0,lz,e,r) for t,j,Q,lQ,f,lf,z0,lz,e,r in [
                 (x,us[0],q0,lq0,l0,ll0,y0,ly0,eq0,r0),
                 (other,us[1],q1,lq1,l1,ll1,y1,ly1,eq1,r1),
                 (top,us[2],q2,lq2,l2,ll2,y2,ly2,eq2,r2)]]
        eq1=lift(ry1,lambda z:value(z,l1))
        eq2=lift(ry2,lambda z:value(z,l2))
        twice0=adj(P.scale(y0,estimate),twice(add(us[0],D.data(eq1)[1])),twice(D.data(eq2)[1]))
        left0=rw(flip(eq1),lambda t:LE(twice(add(us[0],t)),twice(D.data(eq2)[1])),twice0)
        final=rw(flip(eq2),lambda t:LE(twice(add(us[0],us[1])),twice(t)),left0)
        two=twice(O)
        price=cancel_times(twice_pos(pa(6)),adj(final,mul(two,add(*us[:2])),mul(two,us[2])))
        ev=law(det,top,us[2],v,qs[2],parent)
        bound=right(ev,price)
        high=le_lt(bound,lv)
        lu=le_lt(D.in_sum(us[0],us[1]),high)
        lw=le_lt(right(pa(3,us[1],us[0]),D.in_sum(us[1],us[0])),high)
        return intro_exists(result,[(us[0],lu),(us[1],lw)],pack(qs[0],qs[1],bound))

    def quotient(_,ll,e):
        p0=add(mul(A,q),l)
        q1,q2=suc(q),suc(suc(q))
        r1,r2=add(l,a),add(l,twice(s))
        e1=trans(lift(e,lambda k:add(k,add(A,a))),norm(add(p0,add(A,a)),add(mul(A,q1),r1)))
        e2=trans(lift(e,lambda k:add(k,twice(s))),norm(add(p0,twice(s)),add(mul(A,q),r2)))
        def cap(q0,l0,eq):
            ng=hyp(LE(suc(J),q0))
            more=D.times_l(pa0,ng)
            bad=le_le(more,right(flip(eq),D.in_sum(mul(A,q0),l0)))
            return prove_by_contra(ng.f,fit,bad)
        lq1=cap(q1,r1,e1)
        lq=lt_trans(at(D.gt,q),lq1)
        def first(ly,g):
            ry=proj(g,1)
            def second(lz,t):
                rz=proj(t,1)
                ez=law(rule,q,law(D.pred,q,J,lq1),y,ly,z,lz,ry,rz)
                begin=[q,lq,l,ll,y,ly,ry,refl(y),e]
                def low(lr1):
                    end=[q1,lq1,r1,lr1,z,lz,rz,ez,e1]
                    def ordinary(lr2):
                        cc=proj(at(curve,b,r1,l,r2),0)
                        pay=apply(cc,refl(r1),norm(r2,add(r1,b)))
                        return output(*begin,q,lq,r2,lr2,y,ly,ry,refl(y),e2,*end,pay)
                    def carry(r,er):
                        start=trans(er,norm(r2,add(r1,b)))
                        # r+B = v+b, v<B, so r<=b.
                        bad=hyp(LT(b,r))
                        clash=lt_trans(add_lt(lr1,b),D.add_l(A,bad))
                        small=prove_by_contra(bad.f,H(start,clash),pa(15,add(r1,b)))
                        lr=le_lt(small,lt_le(at(D.gt,b),le_le(D.in_sum(s,s),pp)))
                        ee=combine(e2,lift(flip(er),lambda t:add(mul(A,q),t)),
                                   norm(add(mul(A,q),add(A,r)),add(mul(A,q1),r)))
                        cc=split(at(curve,b,r1,l,r),3)[2]
                        pay=apply(cc,refl(r1),start,small)
                        return output(*begin,q1,lq1,r,lr,z,lz,rz,ez,ee,*end,pay)
                    return decide(LT(r2,A),ordinary,lambda ng:diff(ng,carry))
                def overflow(f,ef):
                    # A+f=l+a. Also A+(f+b)=l+2s < 2A.
                    ef0=combine(e1,lift(flip(ef),lambda t:add(mul(A,q1),t)),
                                      norm(add(mul(A,q1),add(A,f)),add(mul(A,q2),f)))
                    lq2=cap(q2,f,ef0)
                    r=add(f,b)
                    er=combine(flip(pa(2,A,f,b)),lift(ef,lambda t:add(t,b)),norm(add(r1,b),r2))
                    high=lt_le(add_lt(ll,twice(s)),D.plus_l(A,pp))
                    ng=hyp(LE(A,r))
                    lr=prove_by_contra(ng.f,D.L(flip(er),high),D.plus_l(A,ng))
                    lf=le_lt(D.in_sum(f,b),lr)
                    new=combine(e2,lift(flip(er),lambda t:add(mul(A,q),t)),
                                    norm(add(mul(A,q),add(A,r)),add(mul(A,q1),r)))
                    def final(lz2,g2):
                        rz2=proj(g2,1)
                        ez2=trans(law(rule,q1,law(D.pred,q1,J,lq2),z,lz,z2,lz2,rz,rz2),lift(ez,twice))
                        cc=split(at(curve,b,f,l,r),3)[1]
                        pay=apply(cc,flip(ef),refl(r))
                        return output(*begin,q1,lq1,r,lr,z,lz,rz,ez,new,q2,lq2,f,lf,z2,lz2,rz2,ez2,ef0,plus_bounds(pay,pay))
                    return get(inst(powers,q2,lq2),z2,final)
                return decide(LT(r1,A),low,lambda ng:diff(ng,overflow))
            return get(inst(powers,q1,lq1),z,second)
        return get(inst(powers,q,lq),y,first)
    done=wrap_ex(law(D.div,A,pa0,x),[q,l],quotient)
    return gens([x,v],intros([fit.f,lv.f,parent.f],done))


def account(tag,w):
    p=V(609)
    return Bex(p,limit,AND(R(tag,p),quant(p,w)))


def tag(t,j,x):
    return add(mul(add(mul(t,suc(L)),j),C),x)


def score(t,j,x,v):
    return R(tag(t,j,x),v)


def label(t,j,x,w):
    return account(tag(t,j,x),w)


def game():
    global K,stride,tau,p0,p1,limit,H0,D0,allow,fit,ps0,cap,room,ltC,root,branch,unique,tt,l0,l1,top,bot
    K,stride,tau,p0,p1=vs(640,5)
    limit=mul(A,suc(J))
    H0,D0=value(p0,Z),value(p1,Z)
    allow=hyp(LE(H0,mul(D0,stride)))
    fit=hyp(LE(mul(stride,K),B))
    ps0=hyp(LT(Z,stride))
    cap=hyp(LT(H0,C))
    room=hyp(LT(O,B))
    ltC=hyp(LT(N,C))
    tt=hyp(LE(tau,J))
    l0,l1=hyp(LT(p0,C)),hyp(LT(p1,C))
    top=hyp(scaled(J,p0))
    bot=hyp(scaled(tau,p1))
    t,j,x,p,d,e=vs(645,6)
    root=hyp(Ball(t,K,score(t,Z,Z,mul(A,J))))
    def holds(v,w):
        return AND(score(t,suc(j),twice(x),v),score(t,suc(j),suc(twice(x)),w))
    f=add(e,twice(s))
    state=Bex(e,limit,AND(EQ(p,add(e,add(A,a))),OR(holds(e,f),holds(f,e))))
    branch=hyp(every([(t,K),(j,L),(x,C),(p,limit)],chain(LT(twice(x),N),score(t,j,x,p),state)))
    unique=hyp(every([(t,K),(j,suc(L)),(x,C),(p,limit),(d,limit)],chain(
                          score(t,j,x,p),score(t,j,x,d),EQ(p,d))))


def monotonous():
    j,z,y=vs(652,3)
    def I(q):
        return IF(LE(q,J),Ball(z,C,chain(scaled(q,z),LE(tau,q),LE(p1,z))))
    def at0(q,lq):
        same=power_unique(q,D.bounded_succ(lq),p1,l1,rw(hyp(EQ(tau,q)),lambda v:scaled(v,p1),bot),
                          z,hyp(LT(z,C)),hyp(scaled(q,z)))
        return same_le(same)
    def close(q,pr):
        return intro(LE(q,J),intro_all([(z,C)],intros([scaled(q,z),LE(tau,q)],pr)))
    zero=with_le(hyp(LE(tau,Z)),lambda bad:absurd(bad,pa(5,tau),LE(p1,z)),
                         lambda e:at0(Z,hyp(LE(Z,J))))
    lj=hyp(LE(suc(j),J))
    def advance(small):
        step=lt_le(at(D.gt,j),lj)
        def got(ly,prev):
            ry=proj(prev,1)
            dy=law(rule,j,step,y,ly,z,hyp(LT(z,C)),ry,hyp(scaled(suc(j),z)))
            prior=law(hyp(I(j)),weak_lt(step),y,ly,ry,D.from_succ(tau,j,small))
            return le_le(prior,right(flip(dy),D.in_sum(y,y)))
        return get(inst(powers,j,lt_trans(step,at(D.gt,J))),y,got)
    nxt=with_le(hyp(LE(tau,suc(j))),advance,lambda e:at0(suc(j),lj))
    return induction(j,I(j),close(Z,zero),close(suc(j),nxt))


def label_guards(det,splitter):
    t=V(203)
    j,x,c,d,l,r=vs(204,6)
    lt,lx,lc,ld=[hyp(LT(q,b)) for q,b in ((t,K),(x,C),(c,C),(d,C))]
    r0=inst(root,t,lt)
    phase=mul(A,J)
    topval=certify(phase,H0,J,at(D.gt,J),Z,pa0,p0,l0,flip(pa(1,phase)),top)
    initial=intro_all([(t,K)],give(label(t,Z,Z,H0),phase,D.mul_l(pa0,at(D.gt,J)),pair(r0,topval)))
    p,q,e=vs(660,3)
    c0,d0=hyp(label(t,j,x,c)),hyp(label(t,j,x,d))
    def first(lp,data):
        r1,quant1=split(data)
        def second(lq,data2):
            r2,quant2=split(data2)
            eq=law(unique,t,lt,j,hyp(LT(j,suc(L))),x,lx,p,lp,q,lq,r1,r2)
            return law(det,p,c,d,quant1,rw(flip(eq),lambda z:quant(z,d),quant2))
        return get(d0,q,second)
    solo=intro_all([(t,K),(j,suc(L)),(x,C),(c,C),(d,C)],intros([c0.f,d0.f],get(c0,p,first)))
    def children(left0,right0):
        return conj(label(t,suc(j),twice(x),left0),label(t,suc(j),suc(twice(x)),right0),LE(add(left0,right0),c))
    goal=some([(l,C),(r,C)],children(l,r))
    low=hyp(LT(twice(x),N))
    def here(lp,data):
        rp,quant0=split(data)
        def edge(le,info):
            same,options=split(info)
            parent=add(e,add(A,a))
            limit0=D.L(same,lp)
            f=add(e,twice(s))
            part=law(splitter,e,c,limit0,lc,rw(same,lambda z:quant(z,c),quant0))
            lf=le_lt(derive(f,parent,pp,pa(5,a)),limit0)
            l0,r0=vs(665,2)
            def got(ll,lr,res):
                left0,right0,budget=split(res,3)
                def choose(reverse):
                    rl,rr=split(hyp(W.expr[options.f][1+int(reverse)]))
                    qs=[(e,le,l0,ll,left0),(f,lf,r0,lr,right0)]
                    if reverse:qs.reverse()
                    (u,lu,m0,lm,pu),(v,lv,m1,ln,pv)=qs
                    part0=give(label(t,suc(j),twice(x),m0),u,lu,pair(rl,pu))
                    part1=give(label(t,suc(j),suc(twice(x)),m1),v,lv,pair(rr,pv))
                    pay=left(pa(3,l0,r0),budget) if reverse else budget
                    return intro_exists(goal,[(m0,lm),(m1,ln)],pack(part0,part1,pay))
                return cases(options,choose(False),choose(True))
            return wrap_ex(part,[l0,r0],got)
        return get(law(branch,t,lt,j,hyp(LT(j,L)),x,lx,p,lp,low,rp),e,edge)
    expansion=intro_all([(t,K),(j,L),(x,C),(c,C)],intros([low.f,c0.f],get(c0,p,here)))
    return initial,expansion,solo


def combine_all():
    det=deterministic()
    split0=split_bound(det)
    game()
    guards=label_guards(det,split0)
    def rename(v):
        return 800+v if 80<=v<=86 or v==97 else v
    packing=specialize.copy('narrow/packing',account,rename)
    def positive(lw,g):
        pos,r=split(g)
        eq=power_unique(tau,D.bounded_succ(tt),V(670),lw,r,p1,l1,bot)
        return H(eq,pos)
    low=get(inst(powers,tau,D.bounded_succ(tt)),V(670),positive)
    aa=D.L(pa(9,A),D.mul_l(pa0,pa0))
    pf=lt_le(twice_pos(aa),D.in_sum(twice(sq(A)),sq(add(A,Z))))
    pd=D.L(pa(9,p1),D.mul_l(low,pf))
    core=at(packing,h,rad,U,m,B,L,T,C,H0,K,D0,stride)
    pre=[*map(hyp,Y.assumptions()),Y.broom,Y.big,ltC,cap,room,pd,ps0,fit,allow,*guards]
    assign,safe=split(apply(core,*pre))
    mono=monotonous()
    x,t,u,w,p,q,v,z=vs(671,8)
    threshold=mul(A,tau)
    def result(y):
        return Ball(t,K,Bex(p,threshold,score(t,L,y,p)))
    def leaf(lx,f):
        lt=hyp(LT(t,K))
        def placed(lu,lw,vals):
            run,label0,pay=split(vals,3)
            small=law(f,t,lt,u,lu,w,lw,run,label0,pay)
            def scored(lp,g):
                r,code=split(g)
                def lower(lq,lv,lz,info):
                    e,rz,ev=split(info,3)
                    high=hyp(LE(threshold,p))
                    bad=hyp(LT(q,tau))
                    upper=location(p,q,v,lv,e)[1]
                    clash=lt_le(upper,D.times_l(pa0,D.discard(q,tau,bad)))
                    above=prove_by_contra(bad.f,clash,high)
                    large=law(mono,q,D.from_succ(q,J,lq),z,lz,rz,above)
                    f0=F(A,Z)
                    f1=F(A,v)
                    grow=derive(f0,f1,pa(5,sq(v)),pa(5,twice(mul(A,v))))
                    gain=le_le(P.scale(p1,grow),right(pa(12,f1,z),left(pa(12,f1,p1),P.scale(f1,large))))
                    return prove_by_contra(high.f,small,right(flip(ev),gain))
                return give(Bex(p,threshold,score(t,L,x,p)),p,wrap_ex(code,[q,v,z],lower),r)
            return get(label0,p,scored)
        choose=wrap_ex(law(assign,t,lt,x,lx,lx),[u,w],placed)
        return give(Bex(x,N,result(x)),x,lx,intro_all([(t,K)],choose))
    return get(safe,x,leaf)


def main():
    init()
    th=combine_all()
    guards=[*Y.assumptions(),Y.broom.f,Y.big.f,JA.f,wtab.f,powers.f,rule.f,
            root.f,unique.f,branch.f,top.f,l0.f,bot.f,l1.f,tt.f,
            ltC.f,cap.f,room.f,ps0.f,fit.f,allow.f]
    W.finish(gens([h,rad,U,m,B,L,T,C,b,J,table,K,p0,tau,p1,stride],intros(guards,th)))


if __name__=='__main__':main()
