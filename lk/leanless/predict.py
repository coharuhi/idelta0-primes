"""One sign word that agrees only moderately with every given prediction word."""
from common import *
from leanless.tiny import vs, some, every, many, ors, decide, unique_digit
import leanless.tiny as Y
import polynomial as P
from proof.library.large_normal import setup_normal
import inst as specialize


def predict(t,j,x,k,y,r):
    even=EQ(y,twice(x))
    odd=EQ(y,suc(twice(x)))
    def yes(b):
        return AND(b,EQ(r,suc(k)))
    def no(b):
        return AND(b,EQ(r,k))
    return AND(IF(R(t,j),OR(yes(odd),no(even))),IF(-R(t,j),OR(yes(even),no(odd))))


def count(t,j,x,k):
    return sub(run.run(Z,j,x,k),test,t)


def start():
    global h,rad,U,m,C,N,B,L,T,Z,O,test,run,A,b,s,a,K,d,J,table,p0,p1,tau,stride,lC,nC,derive,norm,adj
    Y.setup_tiny('certs/narrow/predict.lk',198)
    Z,O=W.Z,W.O
    h,rad,U,m,N,L,T=Y.params()
    B,C=V(198),Y.B
    b,J,table=vs(600,3)
    s=suc(b)
    a=suc(s)
    A=twice(mul(s,s))
    K,stride,tau,p0,p1=vs(640,5)
    test,d=vs(950,2)
    run=Y.History(lambda *args:predict(test,*args),970,True)
    lC=hyp(LT(L,C))
    nC=hyp(LT(N,C))
    norm,adj,derive=setup_normal()


def track():
    # Two runs spelling the same word have the same score, which is at most their length.
    j,y,k,r,x,u,z,v=vs(920,8)
    args=[(e,C) for e in (y,k,r)]
    ly,lk,lr=[hyp(LT(e,C)) for e,_ in args]
    def hs(i):
        return [count(test,i,y,k),count(test,i,y,r)]
    def I(i):
        return IF(LT(i,suc(L)),every(args,chain(*hs(i),AND(EQ(k,r),LE(k,i)))))
    def close(i,p):
        return intro(LT(i,suc(L)),intro_all(args,intros(hs(i),p)))
    def initial(k,lk):
        inv=proj(inst(run.zero,Z,Y.bpos),1)
        return proj(use(many(inv,(y,ly),(k,lk)),hyp(count(test,Z,y,k))),1)
    f,g=initial(k,lk),initial(r,lr)
    zero=close(Z,pair(trans(f,flip(g)),same_le(f)))
    lj=use(at(D.pred,j,L),hyp(LT(suc(j),suc(L))))
    def prior(k,lk):
        return use(many(use(at(run.less,j),Y.lower(j,lj)),(Z,Y.bpos),(y,ly),(k,lk)),hyp(count(test,suc(j),y,k)))
    def first(lx,lu,data1):
        a,b=split(data1)
        def second(lz,lv,data2):
            c,d=split(data2)
            def bit(bit,pr):
                opt1=use(proj(b,bit),pr)
                opt2=use(proj(d,bit),pr)
                def choose(i,j0):
                    e,eq=split(hyp(W.expr[opt1.f][i+1]))
                    f,ff=split(hyp(W.expr[opt2.f][j0+1]))
                    b0=O if i==bit else Z
                    b1=O if j0==bit else Z
                    def term(x,e,b):
                        return trans(e,flip(pa(1,twice(x)))) if b==Z else e
                    xz,same=unique_digit(y,x,b0,z,b1,Y.ibit(b0),Y.ibit(b1),term(x,e,b0),term(z,f,b1))
                    if i!=j0:
                        bad=D.L(same if b0==Z else flip(same),pa(6))
                        return absurd(bad,pa(15,O),AND(EQ(k,r),LE(k,suc(j))))
                    old=many(use(hyp(I(j)),lt_trans(lj,at(D.gt,L))),(x,lx),(u,lu),(v,lv))
                    uv,uj=split(apply(old,a,rw(flip(xz),lambda t:count(test,j,t,v),c)))
                    price=D.add_r(uj,O) if i==0 else le_le(uj,weak_lt(at(D.gt,j)))
                    return pair(combine(eq,lift(uv,suc) if i==0 else uv,flip(ff)),left(flip(eq),price))
                def row(i):
                    return cases(opt2,choose(i,0),choose(i,1))
                return cases(opt1,row(0),row(1))
            return decide(R(test,j),lambda pr:bit(0,pr),lambda pr:bit(1,pr))
        return wrap_ex(prior(r,lr),[z,v],second)
    step=wrap_ex(prior(k,lk),[x,u],first)
    return gen(test,induction(j,I(j),zero,close(suc(j),step)))


def stamp(t,j,x):
    return add(mul(add(mul(t,suc(L)),j),C),x)


def measure(j,k,p):
    return EQ(add(mul(j,add(A,a)),p),add(mul(L,add(A,a)),mul(twice(s),k)))


def phase(tag,p):
    t,j,x,k=vs(980,4)
    return some([(t,K),(j,suc(L)),(x,C),(k,C)],conj(
         EQ(tag,stamp(t,j,x)),count(t,j,x,k),measure(j,k,p)))


def make(t,lt,j,lj,x,lx,k,lk,p,trajectory,eq):
    target=stamp(t,j,x)
    return intro_exists(phase(target,p),[(t,lt),(j,lj),(x,lx),(k,lk)],pack(refl(target),trajectory,eq))


def decode(t,j,lj,x,lx,p,record,fresh,fn):
    w,i,y,k=vs(fresh,4)
    def got(lw,li,ly,lk,info):
        e,way,ev=split(info,3)
        def identify(b,pos,u,r,v,s,l1,l2,g):
            m=add(mul(u,b),r)
            def canonical(q,r,e):
                return trans(e,lift(pa(12,q,b),lambda k:add(k,r)))
            g0,g1=canonical(u,r,refl(m)),canonical(v,s,g)
            uv=D.compare(pos,u,v,*D.under(b,m,pos,u,r,l1,g0),*D.under(b,m,pos,v,s,l2,g1))
            same=cancel_left(combine(flip(g0),g1,lift(flip(uv),lambda k:add(mul(b,k),s))),r,s)
            return uv,same
        a1,a2=add(mul(t,suc(L)),j),add(mul(w,suc(L)),i)
        above,xy=identify(C,Y.bpos,a1,x,a2,y,lx,ly,e)
        tw,ji=identify(suc(L),at(D.zgt,L),t,j,w,i,lj,li,above)
        wt=rw(flip(tw),lambda q:count(q,i,y,k),way)
        wj=rw(flip(ji),lambda q:count(t,q,y,k),wt)
        wx=rw(flip(xy),lambda q:count(t,j,q,k),wj)
        price=rw(flip(ji),lambda q:measure(q,k,p),ev)
        return fn(k,lk,wx,price)
    return wrap_ex(record,[w,i,y,k],got)


def phase_rules(tracks):
    t,j,x,p,v,e=vs(645,6)
    maxp=mul(A,suc(J))
    lt,lj,lx,lp=[hyp(LT(q,bound)) for q,bound in ((t,K),(j,suc(L)),(x,C),(p,maxp))]
    initial=mul(A,J)
    src=proj(inst(run.zero,Z,Y.bpos),0)
    init0=at(gen(test,src),t)
    eq0=combine(norm(add(mul(Z,add(A,a)),initial),initial),hyp(EQ(initial,mul(L,add(A,a)))),
               norm(mul(L,add(A,a)),add(mul(L,add(A,a)),mul(twice(s),Z))))
    root=intro_all([(t,K)],make(t,lt,Z,at(D.zgt,L),Z,Y.bpos,Z,Y.bpos,initial,init0,eq0))
    def record(p):return hyp(phase(stamp(t,j,x),p))
    def first(k,lk,run1,eq1):
        def second(r,lr,run2,eq2):
            ih=many(use(at(tracks,t,j),lj),(x,lx),(k,lk),(r,lr))
            kr=proj(apply(ih,run1,run2),0)
            mid=lift(kr,lambda w:add(mul(L,add(A,a)),mul(twice(s),w)))
            return cancel_left(combine(eq1,mid,flip(eq2)),p,v)
        return decode(t,j,lj,x,lx,v,record(v),994,second)
    solo=intro_all([(t,K),(j,suc(L)),(x,C),(p,maxp),(v,maxp)],
         intros([record(p).f,record(v).f],decode(t,j,lj,x,lx,p,record(p),990,first)))
    prev=hyp(LT(j,L))
    lj0=lt_trans(prev,at(D.gt,L))
    l2=hyp(LT(twice(x),N))
    def holds(f,g):
        return AND(phase(stamp(t,suc(j),twice(x)),f),phase(stamp(t,suc(j),suc(twice(x))),g))
    def edges(e):
        v=add(e,twice(s))
        return OR(holds(e,v),holds(v,e))
    goal=Bex(e,maxp,AND(EQ(p,add(e,add(A,a))),edges(e)))
    def advance(k,lk,trace,eq):
        size=proj(apply(many(use(at(tracks,t,j),lj0),(x,lx),(k,lk),(k,lk)),trace,trace),1)
        high=lt_le(le_lt(size,prev),weak_lt(lC))
        lk1=le_lt(D.discard(k,L,le_lt(size,prev)),lC)
        low=derive(add(A,a),p,same_le(flip(eq)),P.scale(add(A,a),D.discard(j,L,prev)),pa(5,mul(twice(s),k)))
        d=V(998)
        term=add(A,a)
        raw=IF(LT(term,p),Bex(d,suc(p),EQ(add(term,d),p)))
        def large(l):
            return use(fact(raw,line('pa',4,term,p,d)),l)
        def exact(r):
            return give(Bex(d,suc(p),EQ(add(term,d),p)),Z,at(D.zgt,p),trans(pa(1,term),r))
        def placed(_,g):
            pd=trans(flip(g),pa(3,term,d))
            lim=le_lt(right(flip(pd),D.in_sum(d,term)),lp)
            gap=trans(norm(add(mul(suc(j),term),d),add(mul(j,term),add(term,d))),
                       lift(g,lambda z:add(mul(j,term),z)))
            eq0=trans(gap,eq)
            eq1=combine(norm(add(mul(suc(j),term),add(d,twice(s))),add(add(mul(suc(j),term),d),twice(s))),
                        lift(eq0,lambda z:add(z,twice(s))),
                        norm(add(add(mul(L,term),mul(twice(s),k)),twice(s)),
                                  add(mul(L,term),mul(twice(s),suc(k)))))
            forward=use(at(gen(test,run.more),t,j),Y.lower(j,prev))
            def by(bit,pr):
                def child(odd):
                    win=(bit==odd)
                    q,lq=(suc(k),lk1) if win else (k,lk)
                    y,ly=(suc(twice(x)),le_lt(D.discard(twice(x),N,l2),nC)) if odd else (twice(x),lt_trans(l2,nC))
                    g=predict(t,j,x,k,y,q)
                    yes,no=-W.expr[-g][1],-W.expr[-g][2]
                    good,bad=(yes,no) if bit else (no,yes)
                    options=W.expr[good][2]
                    chosen=ors(pair(refl(y),refl(q)),W.expr[options][2 if win else 1],win)
                    true=intro(pr.f,chosen)
                    vacuous=intro(-pr.f,absurd(pr,hyp(-pr.f),W.expr[bad][2]))
                    st=pair(true,vacuous) if bit else pair(vacuous,true)
                    extend=apply(many(forward,(Z,Y.bpos),(x,lx),(k,lk),(y,ly),(q,lq)),trace,st)
                    return make(t,lt,suc(j),add_lt(prev,O),y,ly,q,lq,add(d,twice(s)) if win else d,extend,
                                eq1 if win else eq0)
                data=pair(child(False),child(True))
                return ors(data,W.expr[edges(d)][2 if bit else 1],bit)
            proof=decide(R(t,j),lambda pr:by(True,pr),lambda pr:by(False,pr))
            return give(goal,d,lim,pair(pd,proof))
        return get(with_le(low,large,exact),d,placed)
    branch=intro_all([(t,K),(j,L),(x,C),(p,maxp)],intros([l2.f,record(p).f],
              decode(t,j,lj0,x,lx,p,record(p),990,advance)))
    return root,solo,branch


def theorem():
    init,solo,branch=phase_rules(track())
    def rename(i):
        if 80<=i<=86 or i in (198,600,601,602,640,641,642,643,644):return i+2800
        return i
    game=specialize.copy('narrow/martingale',phase,rename)
    core=at(game,h,rad,U,m,B,L,T,C,b,J,table,K,p0,tau,p1,stride)
    pre=[]
    for i in range(30):
        if i in (16,17,18):
            proof=[init,solo,branch][i-16]
            core=use(core,proof)
        else:
            guard=-W.expr[core.f][1]
            pre.append(guard)
            core=use(core,hyp(guard))
    # m=d A, J=m+d(s+1), tau=d(s+2).
    shape=hyp(EQ(L,mul(d,A)))
    st=hyp(EQ(J,add(L,mul(d,a))))
    en=hyp(EQ(tau,mul(d,suc(a))))
    first=combine(lift(st,lambda v:mul(A,v)),norm(mul(A,add(L,mul(d,a))),add(mul(A,L),mul(mul(d,A),a))),
        lift(flip(shape),lambda v:add(mul(A,L),mul(v,a))),
        norm(add(mul(A,L),mul(L,a)),mul(L,add(A,a))))
    core=cut(first,core)
    last=combine(lift(en,lambda v:mul(A,v)),norm(mul(A,mul(d,suc(a))),mul(mul(d,A),suc(a))),
                           lift(flip(shape),lambda v:mul(v,suc(a))))
    x,t,p,k=vs(1000,4)
    def target(x,t):
        return Bex(k,C,AND(count(t,L,x,k),LT(mul(twice(s),k),mul(L,suc(a)))))
    goal=Bex(x,N,Ball(t,K,target(x,t)))
    def winning(lx,info):
        lt=hyp(LT(t,K))
        def score0(lp,g):
            def got(k,lk,run0,ev):
                eq=cancel_left(ev,p,mul(twice(s),k))
                good=H(last,D.L(eq,lp))
                return give(target(x,t),k,lk,pair(run0,good))
            return decode(t,L,at(D.gt,L),x,lt_trans(lx,nC),p,g,1005,got)
        return give(goal,x,lx,intro_all([(t,K)],get(inst(info,t,lt),p,score0)))
    answer=get(core,x,winning)
    return gens([h,rad,U,m,B,L,T,C,b,J,table,K,p0,tau,p1,stride,d],
                intros([*pre,lC.f,shape.f,st.f,en.f],answer))


def main():
    start()
    W.finish(theorem())


if __name__=='__main__':main()
