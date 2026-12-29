"""One arithmetic growth proof, one fixed graph, and small proofs of all jumps."""
import leanless.tower as tow
from leanless.tower import *
import importlib


def change(p,dst,table):
    """Transport a proof through a formula context by primitive LK inferences."""
    f=p.f
    if f==dst:return p
    if (f,dst) in table:return cut(p,table[f,dst])
    if (-dst,-f) in table:return prove_by_contra(-dst,p,table[-dst,-f])
    if f<0:
        assert dst<0,(show(f),show(dst))
        return prove_by_contra(-dst,p,change(hyp(-dst),-f,table))
    op,x,y=W.expr[f]
    op0,j,k=W.expr[dst]
    assert op==op0 and dst>0,(show(f),show(dst))
    if op=='|':
        def inj(s,t,r):
            val=change(hyp(s),t,table)
            return Fact(dst,val.ctx,line('or',line('w',val.n,r),j,k))
        return cases(p,inj(x,j,k),inj(y,k,j))
    assert op=='E' and j==x,(show(f),show(dst))
    return unpack(p,x,lambda r:choose(dst,x,change(r,k,table)))


def inv(g,l,cap):
    s,t,v,x,y=vs(1550,2)+[V(1560),V(1570),V(1571)]
    a,r,p,d,e=map(V,[530,531,2600,2601,2602])
    outside=OR(LT(r,a),LE(add(a,l),r))
    delta=AND(OR(outside,EQ(p,add(d,e))),IF(outside,EQ(p,d)))
    start=A(a,Ball(p,B,IF(g(a,Z,p),EQ(p,Z))))
    step=All([a,r],Ball(p,B,IF(g(a,suc(r),p),Ball(d,B,
          IF(g(a,r,d),Ball(e,B,IF(weight(r,e),delta)))))))
    return IF(LT(cap,B),conj(All([s,t],Bex(v,B,g(s,t,v))),
         All([s,t],Ball(x,B,IF(g(s,t,x),LE(x,cap)))),
         All([s,t],Ball(x,B,Ball(y,B,chain(g(s,t,x),g(s,t,y),EQ(x,y))))),
         start,step))


def convert_inv(p,l,cap,g,f,lemma):
    tbl={}
    def new(s,t,v):
        x,y=g(s,t,v),f(s,t,v)
        if (x,y) not in tbl:
            x1,y1=split(at(lemma,s,t,v))
            tbl[x,y]=use(x1,hyp(x))
            tbl[y,x]=use(y1,hyp(y))
            assert tbl[x,y].f==y and tbl[y,x].f==x
        return y
    assert p.f==inv(g,l,cap),(show(p.f),show(inv(g,l,cap)))
    return change(p,inv(new,l,cap),tbl)


def named(d,l,s,t,v):
    return let(Q,l,let(S,s,let(w,t,let(T,w,sub(d,V0,v)))))


def enter(dst,p,n):
    if not n:
        assert dst==p.f,(show(dst),show(p.f))
        return p
    _,x,g=W.expr[dst]
    eq=-W.expr[W.expr[-g][2]][1]
    var,t=W.expr[eq][1:]
    assert var==x
    body=-W.expr[W.expr[-g][2]][2]
    return give(dst,t,at(D.gt,t),pair(refl(t),enter(sub(body,x,t),p,n-1)))


def leave(p,n):
    if not n:return p
    _,x,g=W.expr[p.f]
    f=-W.expr[W.expr[-g][2]][2]
    return get(p,V(61+n),lambda _,r:leave(rw(proj(r,0),lambda t:sub(f,x,t),proj(r,1)),n-1))


def base(seed):
    l=O
    s,t,v=trip
    old=lambda s,t,v:G.seed(s,v,t,weight(s,v))
    y=F(l,s,t,v)
    x=old(s,t,v)
    ng=pa(15,O)
    new=pair(intro(ng.f,hyp(x)),intro(-ng.f,absurd(ng,hyp(-ng.f),W.expr[-W.expr[-y][2]][2])))
    assert new.f==y
    eqv=gens(trip,pair(intro(x,new),intro(y,use(proj(hyp(y),0),ng))))
    return convert_inv(seed,l,K,old,lambda *vs:F(l,*vs),eqv)


def equivalent(l,small_bound,stability,child):
    s,t,v=trip
    x=F(l,s,t,v)
    y=named(child,l,s,t,v)
    one,two=split(use(at(stability,l,s,t,v),small_bound))
    p=enter(y,use(one,hyp(x)),4)
    q0=use(two,leave(hyp(y),4))
    return gens(trip,pair(intro(x,p),intro(y,q0)))


def parent(l,pos,large,source):
    """At length h*l > 1, the quotient supplied to the graph must be l."""
    s,t,v=trip
    hl=mul(h,l)
    x=source(s,t,v)
    y=F(hl,s,t,v)
    pre,ex=[-i for i in W.expr[-y][1:]]
    ex=W.expr[ex][2]
    yes=pair(pos,refl(hl))
    bound=D.bounded_succ(D.factor(pos,l))
    formula=lambda z:sub(-W.expr[W.expr[-W.expr[ex][2]][2]][2],q,z)
    assert formula(l)==x,(show(formula(l),6),show(x,6))
    forward=pair(intro(-large.f,absurd(large,hyp(-large.f),W.expr[pre][2])),
                 intro(large.f,give(ex,l,bound,pair(yes,hyp(x)))))
    def got(_,r):
        e=proj(proj(r,0),1)
        same=D.anti(cancel_times(pos,same_le(flip(e))),cancel_times(pos,same_le(e)))
        return rw(same,formula,proj(r,1))
    back=get(use(proj(hyp(y),1),large),V(68),got)
    return gens(trip,pair(intro(x,forward),intro(y,back)))


def sum_proof(depth):
    global F,trip
    trip=vs(40,3)
    top,child,bound,refs=build(1<<depth,2048)
    print('stabilization',W.total_lines,len(W.expr),flush=True)
    F=lambda l,s,t,v:graph(top,l,s,t,v)
    le=LE(Q,bound)
    a0=Fact(child,frozenset([le,top]),refs[0])
    b0=Fact(top,frozenset([le,child]),refs[1])
    stability=gens([Q,S,T,V0],intro(le,pair(intro(top,a0),intro(child,b0))))
    gamma,seed=flat.premises(at(flat.template('seed',weight,params,{}),*params))
    ph=hyp(gamma[-1])
    initial=base(seed)
    print('seed',W.total_lines,len(W.expr),flush=True)
    l,c=vs(38,2)
    fac=G.powers(h,depth)[-1]
    bound_eq=pa(10,fac)
    fac2,steps=normalized(bound)
    assert fac2==mul(fac,O)
    x0=LE(mul(h,l),fac)
    fits=hyp(x0)
    # Combine the reassociations in the reverse direction.
    r=right(flip(bound_eq),fits)
    for z,b1 in reversed(steps):r=right(pa(11,z,z,b1),r)
    little=cancel_times(ph,r)
    one=equivalent(l,little,stability,child)
    old=lambda *args:F(l,*args)
    aux=lambda *args:named(child,l,*args)
    pr=hyp(inv(old,l,c))
    begin=convert_inv(pr,l,c,old,aux,one)
    gg,step=flat.premises(at(flat.template('grow',weight,params,{1:aux},lambda i:aliases.get(i,i)),
                              *params,l,c))
    assert gg==gamma
    grow=use(step,begin)
    src=flat.relation(grow.f,V)
    pos=hyp(LT(Z,l))
    big=hyp(LT(O,h))
    large=lt_le(big,right(pa(12,l,h),D.factor(pos,h)))
    two=parent(l,ph,large,src)
    out=convert_inv(grow,mul(h,l),mul(h,c),src,lambda *args:F(mul(h,l),*args),two)
    step=gens([l,c],intros([pos.f,fits.f,pr.f],out))
    print('growth',W.total_lines,len(W.expr),flush=True)
    return step,initial,gamma,fac,big,ph


def close(step,initial,gamma,fac,big,ph,depth):
    def I(l,c):return inv(lambda *args:F(l,*args),l,c)
    z,c=vs(38,2)
    power=h
    pos=ph
    h1=hyp(EQ(O,h))
    unit=h1
    for _ in range(depth):
        p=mul(power,power)
        limit=hyp(LE(mul(p,z),fac))
        zp=hyp(LT(Z,z))
        pr=hyp(I(z,c))
        hi=left(pa(11,power,power,z),limit)
        mid=mul(power,z)
        lo=le_le(D.factor(pos,mid),hi)
        first=apply(at(step,z,c),zp,lo,pr)
        pz=L(pa(9,power),D.mul_l(pos,zp))
        res=apply(at(step,mid,mul(power,c)),pz,hi,first)
        res=rw(flip(pa(11,power,power,z)),lambda u:I(u,mul(power,mul(power,c))),res)
        res=rw(flip(pa(11,power,power,c)),lambda u:I(mul(p,z),u),res)
        step=gens([z,c],intros([zp.f,limit.f,pr.f],res))
        unit=combine(flip(pa(10,O)),lift(unit,lambda x:mul(x,O)),lift(unit,lambda x:mul(power,x)))
        pos=L(pa(9,power),D.mul_l(pos,pos))
        power=p
    assert power==fac
    large=apply(at(step,O,K),pa(6),same_le(pa(10,fac)),initial)
    large=rw(pa(10,fac),lambda x:I(x,mul(fac,K)),large)
    short=rw(unit,lambda l:I(l,K),initial)
    short=rw(combine(flip(pa(10,K)),pa(12,K,O),lift(unit,lambda x:mul(x,K))),lambda c:I(fac,c),short)
    done=D.with_le(use(pa(7,h),ph),lambda _:large,lambda _:short)
    cut0=at(flat.template('clip',weight,params,{1:lambda *args:F(fac,*args)}),
            *params,fac,mul(fac,K),N)
    hs,r=flat.premises(cut0)
    assert hs==gamma
    return gens([h,B,U,b,N,K],intros(hs,use(r,done)))


def main(depth):
    global weight
    weight=R
    tow.init('certs/narrow/fastsum.lk',weight)
    for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        globals()[name]=getattr(tow,name)
    step,initial,gamma,fac,big,ph=sum_proof(depth)
    W.finish(close(step,initial,gamma,fac,big,ph,depth))
    print('end',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
