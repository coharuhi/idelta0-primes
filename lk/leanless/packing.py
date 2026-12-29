"""From integer upper bounds on a binary tree to a word avoiding all heavy leaves."""
from common import *
from leanless.tiny import vs, some, every, many, ors, decide, split_last, half_bound, half_small
import leanless.tiny as Y
import polynomial as P
from proof.library.large_normal import setup_normal
import inst as specialize
import amplify as amp
from pathlib import Path


def Wt(t,j,x,w):
    return R(add(mul(add(mul(t,suc(L)),j),C),x),w)


def both(t,j,x,c,l,r):
    return conj(Wt(t,suc(j),twice(x),l),Wt(t,suc(j),suc(twice(x)),r),LE(add(l,r),c))


def halves(x,a,y,z,l):
    return OR(AND(EQ(y,twice(x)),EQ(z,a)),AND(EQ(y,suc(twice(x))),EQ(z,add(a,l))))


def step(t,j,x,a,y,z):
    c,l,r=vs(218,3)
    return some([(q,C) for q in (c,l,r)],conj(Wt(t,j,x,c),both(t,j,x,c,l,r),halves(x,a,y,z,l)))


def open_run(t,j,x,a):
    return sub(Run.run(Z,j,x,a),test,t)


def start():
    global h,A,U,m,C,L,T,N,B,Z,O,H0,D0,K,test,root,branch,unique,Run,cap,fit,room,base,ltC,derive
    Y.setup_tiny('certs/narrow/packing.lk',198)
    Z,O=W.Z,W.O
    h,A,U,m,N,L,T=Y.params()
    B,C=V(198),Y.B
    H0,D0,K,test=vs(200,4)
    # H0 is the per-test budget. D0 is the cutoff. K counts tests.
    ltC=hyp(LT(N,C))
    cap=hyp(LT(H0,C))
    room=hyp(LT(O,B))
    base=hyp(LT(Z,D0))
    j,x,c,d,l,r=vs(204,6)
    root=hyp(Ball(test,K,Wt(test,Z,Z,H0)))
    branch=hyp(every([(test,K),(j,L),(x,C),(c,C)],chain(LT(twice(x),N),Wt(test,j,x,c),
                     some([(l,C),(r,C)],both(test,j,x,c,l,r)))))
    unique=hyp(every([(test,K),(j,suc(L)),(x,C),(c,C),(d,C)],chain(
                     Wt(test,j,x,c),Wt(test,j,x,d),EQ(c,d))))
    Run=Y.History(lambda *args:step(test,*args),210,True)
    _,_,derive=setup_normal()


def covered(t,j,x):
    a,c=vs(221,2)
    return some([(a,C),(c,C)],conj(open_run(t,j,x,a),Wt(t,j,x,c),LE(add(a,c),H0)))


def total():
    y,x,b,a,c,l,r=vs(224,7)
    lt=hyp(LT(test,K))
    ly=hyp(LT(y,N))
    def statement(j,q):
        return every([(test,K),(y,N)],IF(LT(y,q),covered(test,j,y)))
    def close(q,res):
        return intro_all([(test,K),(y,N)],intro(LT(y,q),res))
    def initial():
        pr=proj(inst(Run.zero,Z,Y.bpos),0)
        data=pack(pr,inst(root,test,lt),same_le(P.identity_eq(add(Z,H0),H0)))
        val=intro_exists(covered(test,Z,Z),[(Z,Y.bpos),(H0,cap)],data)
        return close(O,rw(flip(Y.lt1(y,hyp(LT(y,O)))),lambda t:covered(test,Z,t),val))
    def advance(j,p,lj,lp,old):
        def div(lb,e):
            lx=half_bound(y,x,b,ly,lb,e)
            xp=half_small(x,b,y,p,e,hyp(LT(y,twice(p))))
            l2=le_lt(right(flip(e),D.in_sum(twice(x),b)),ly)
            def got(la,lc,info):
                pr,weight,budget=split(info,3)
                children=apply(many(branch,(test,lt),(j,lj),(x,lt_trans(lx,ltC)),(c,lc)),l2,weight)
                def choose(ll,lr,hh):
                    wl,wr,size=split(hh,3)
                    def side(k,eq):
                        ye=combine(e,lift(eq,lambda i:add(twice(x),i)),
                                  pa(1,twice(x)) if k==Z else refl(suc(twice(x))))
                        if k==Z:
                            z,lz,f,lf,w=a,la,l,ll,wl
                            case=ors(pair(ye,refl(a)),W.expr[halves(x,a,y,z,l)][2])
                            price=derive(add(a,l),H0,size,budget,pa(5,r))
                        else:
                            z,f,lf,w=add(a,l),r,lr,wr
                            price=derive(add(z,r),H0,size,budget)
                            lz=le_lt(le_le(D.in_sum(z,r),price),cap)
                            case=ors(pair(ye,refl(z)),W.expr[halves(x,a,y,z,l)][1],False)
                        w=rw(flip(ye),lambda v:Wt(test,suc(j),v,f),w)
                        st=intro_exists(step(test,j,x,a,y,z),[(c,lc),(l,ll),(r,lr)],pack(weight,hh,case))
                        new=many(use(at(Run.more,j),Y.lower(j,lj)),(Z,Y.bpos),(x,lt_trans(lx,ltC)),(a,la),
                               (y,lt_trans(ly,ltC)),(z,lz))
                        return intro_exists(covered(test,suc(j),y),[(z,lz),(f,lf)],pack(apply(new,pr,st),w,price))
                    return Y.binary(b,lb,side)
                return wrap_ex(children,[l,r],choose)
            return wrap_ex(use(many(old,(test,lt),(x,lx)),xp),[a,c],got)
        return close(twice(p),split_last(y,x,b,div))
    return Y.over_clock(statement,initial,advance)


def separate():
    """For each test and each point, at most one interval containing it at a given depth."""
    from types import SimpleNamespace
    point=V(231)
    j=V(232)
    y,z,c,Y0,Z0,C0=names=vs(233,6)
    args=[(k,C) for k in names]
    lt=hyp(LT(test,K))
    def data(i,y,z,c):
        return [open_run(test,i,y,z),Wt(test,i,y,c),LE(z,point),LT(point,add(z,c))]
    def pre(i):
        return data(i,y,z,c)+data(i,Y0,Z0,C0)
    def I(i):
        return IF(LT(i,suc(L)),every(args,chain(*pre(i),AND(EQ(y,Y0),EQ(z,Z0)))))
    def close(i,result):
        return intro(LT(i,suc(L)),intro_all(args,intros(pre(i),result)))
    def init(y,z):
        inv=proj(inst(Run.zero,Z,Y.bpos),1)
        return split(apply(many(inv,(y,hyp(LT(y,C))),(z,hyp(LT(z,C)))),hyp(open_run(test,Z,y,z))))
    first=init(y,z)
    second=init(Y0,Z0)
    start=close(Z,pair(*[trans(u,flip(v)) for u,v in zip(first,second)]))
    lj=use(at(D.pred,j,L),hyp(LT(suc(j),suc(L))))
    lev=add_lt(lj,O)
    def same(x,lx,v,lv,a,w,lw,b):
        return apply(many(unique,(test,lt),(suc(j),lev),(x,lx),(v,lv),(w,lw)),a,b)
    def pred(y,z,c,offset,fn):
        current,weight,lo,hi=map(hyp,data(suc(j),y,z,c))
        ly,lz,lc=[hyp(LT(q,C)) for q in (y,z,c)]
        prev=use(many(use(at(Run.less,j),Y.lower(j,lj)),(Z,Y.bpos),(y,ly),(z,lz)),current)
        x,a,w,l,r=vs(offset,5)
        def old(lx,la,g):
            run,tr=split(g)
            def got(lw,ll,lr,h0):
                p0,h1,sides=split(h0,3)
                wl,wr,pay=split(h1,3)
                def side(right):
                    eq,eqz=split(hyp(W.expr[sides.f][1+int(right)]))
                    t,v,lv,wt,origin=(suc(twice(x)),r,lr,wr,add(a,l)) if right else (twice(x),l,ll,wl,a)
                    curr=rw(flip(eq),lambda q:Wt(test,suc(j),q,v),wt)
                    cv=same(y,ly,c,lc,weight,v,lv,curr)
                    low=left(eqz,lo)
                    top=H(combine(lift(eqz,lambda u:add(u,c)),lift(cv,lambda u:add(origin,u))),hi)
                    l2=D.L(eq,ly)
                    if right:
                        l2=lt_trans(at(D.gt,twice(x)),l2)
                        oldlo=le_le(D.in_sum(a,l),low)
                        oldhi=lt_le(top,derive(add(origin,v),add(a,w),pay))
                    else:
                        oldlo=low
                        oldhi=lt_le(top,derive(add(origin,v),add(a,w),pay,pa(5,r)))
                    return fn(SimpleNamespace(x=x,a=a,w=w,l=l,l2=l2,wl=wl,ll=ll,eq=eq,eqz=eqz,
                          args=[(x,lx),(a,la),(w,lw)],facts=[run,p0,oldlo,oldhi],side=right,
                          low=low,top=top))
                return cases(sides,side(False),side(True))
            return wrap_ex(tr,[w,l,r],got)
        return wrap_ex(prev,[x,a],old)
    def siblings(p,q):
        old=many(use(hyp(I(j)),lt_trans(lj,at(D.gt,L))),*p.args,*q.args)
        ex,ea=split(apply(old,*p.facts,*q.facts))
        xx=lift(ex,twice)
        ql=rw(flip(xx),lambda v:Wt(test,suc(j),v,q.l),q.wl)
        el=same(twice(p.x),p.l2,p.l,p.ll,p.wl,q.l,q.ll,ql)
        total=combine(lift(ea,lambda a:add(a,p.l)),lift(el,lambda l:add(q.a,l)))
        if p.side!=q.side:
            goal=AND(EQ(y,Y0),EQ(z,Z0))
            if p.side:return absurd(q.top,left(total,p.low),goal)
            return absurd(H(total,p.top),q.low,goal)
        xy=combine(p.eq,lift(xx,suc) if p.side else xx,flip(q.eq))
        ab=combine(p.eqz,total if p.side else ea,flip(q.eqz))
        return pair(xy,ab)
    step=pred(y,z,c,258,lambda p:pred(Y0,Z0,C0,263,lambda q:siblings(p,q)))
    out=use(at(induction(j,I(j),start,close(suc(j),step)),L),at(D.gt,L))
    return gen(point,intro_all([(test,K)],out))


def code(t,i):
    return add(mul(stride,t),i)


def label(x,z):
    t,u,w,i=vs(272,4)
    point=mul(D0,i)
    return some([(t,K),(u,C),(w,C),(i,stride)],conj(
         open_run(t,L,x,u),Wt(t,L,x,w),LE(u,point),LT(point,add(u,w)),EQ(z,code(t,i))))


def good():
    x,t,u,w=vs(272,4)
    return Bex(x,N,every([(t,K),(u,C),(w,C)],chain(
        open_run(t,L,x,u),Wt(t,L,x,w),LE(add(u,w),H0),LT(w,D0))))


def record():
    x,z,t,u,w,q,b=vs(300,7)
    lx=hyp(LT(x,N))
    goal=Bex(V(144),B,label(x,V(144)))
    def winning(lt,lu,lw,loss):
        run,weight,top,large=split(loss,4)
        def div(_,lb,e):
            l,r=D.under(D0,u,base,q,b,lb,e)
            def got(i,lo,hi):
                ub=lt_le(hi,le_le(top,allow))
                p=hyp(LE(stride,i))
                li=prove_by_contra(p.f,ub,D.times_l(base,p))
                y=code(t,i)
                high=D.under(stride,y,ps,t,i,li,refl(y))[1]
                bound=lt_le(high,le_le(D.times_l(ps,D.discard(t,K,lt)),fit))
                proof=intro_exists(label(x,y),[(t,lt),(u,lu),(w,lw),(i,li)],pack(run,weight,lo,hi,refl(y)))
                return give(goal,y,bound,proof)
            def zero(eq):
                same=combine(e,lift(flip(eq),lambda v:add(mul(D0,q),v)),pa(1,mul(D0,q)))
                hi=D.L(same,add_pos_left(u,lt_le(base,large)))
                return got(q,same_le(same),hi)
            def positive(pos):
                # If the remainder is positive, the next grid point lies strictly inside.
                gap=derive(suc(add(mul(D0,q),D0)),add(u,w),same_le(flip(e)),
                      large,use(pa(7,b),pos))
                hi=D.L(flip(D.succmul(D0,q)),lt_le(at(D.gt,add(mul(D0,q),D0)),gap))
                return got(suc(q),weak_lt(r),hi)
            return caseZero(b,zero,positive)
        return wrap_ex(at(use(at(D.div,D0),base),u),[q,b],div)
    pr=wrap_ex(inst(hyp(-good()),x,lx),[t,u,w],winning)
    return intro_all([(V(142),N)],inst(intro_all([(x,N)],pr),V(142),hyp(LT(V(142),N))))


def distinct(overlap,hit):
    x,y,z,t,u,w,i,v,a,c,j=vs(300,11)
    def clash(lx,ly,lz,info):
        l,r,ne=split(info,3)
        def first(lt,lu,lw,li,g):
            def second(lv,la,lc,lj,f):
                run,weight,lo,hi,e=split(g,5)
                alt,weight2,lo2,hi2,e2=split(f,5)
                same=D.compare(ps,t,v,*D.under(stride,z,ps,t,i,li,e),*D.under(stride,z,ps,v,j,lj,e2))
                ij=cancel_left(combine(flip(e),e2,lift(flip(same),lambda k:code(k,j))),i,j)
                point=mul(D0,i)
                back=lift(flip(ij),lambda k:mul(D0,k))
                run2=rw(flip(same),lambda k:open_run(k,L,y,a),alt)
                wt2=rw(flip(same),lambda k:Wt(k,L,y,c),weight2)
                law=many(at(overlap,point),(t,lt),(x,lt_trans(lx,ltC)),(u,lu),(w,lw),
                           (y,lt_trans(ly,ltC)),(a,la),(c,lc))
                xy=proj(apply(law,run,weight,lo,hi,run2,wt2,right(back,lo2),D.L(back,hi2)),0)
                return absurd(xy,ne,good())
            return wrap_ex(r,[v,a,c,j],second)
        return wrap_ex(l,[t,u,w,i],first)
    return wrap_ex(hit,[x,y,z],clash)


def proof():
    global stride,ps,fit,allow
    stride=V(199)
    ps=hyp(LT(Z,stride))
    fit=hyp(LE(mul(stride,K),B))
    allow=hyp(LE(H0,mul(D0,stride)))
    assign=total()
    overlap=separate()
    def rename(v):
        return 500+v if 80<=v<=86 or v==97 else v
    tiny=specialize.copy('narrow/tiny',label,rename)
    arrive=apply(at(tiny,*Y.params(),B),*map(hyp,Y.assumptions()),room,D.in_sum(B,B),record())
    ok=distinct(overlap,arrive)
    safe=prove_by_contra(-good(),ok,hyp(-good()))
    return pair(assign,safe)


def main():
    start()
    p=proof()
    guards=[*Y.assumptions(),Y.broom.f,Y.big.f,ltC.f,cap.f,room.f,base.f,ps.f,fit.f,allow.f,
            root.f,branch.f,unique.f]
    W.finish(gens([*Y.params()[:4],B,L,T,C,H0,K,D0,stride],intros(guards,p)))


if __name__=='__main__':main()
