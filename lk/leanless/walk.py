"""One common selection at each level, under local equalities of ordinary tape totals."""
from common import *
from leanless.tiny import vs,some,every,many
from leanless.clock import law
from proof.library.large_normal import setup_normal
import polynomial as P
import inst as specialize
import sys


def unpack_exists(th,x):
    tag,v,b=W.expr[th]
    assert tag=='E'
    return -W.expr[-sub(b,v,x)][2]


def unpack_all(th,x):
    tag,v,b=W.expr[-th]
    assert tag=='E'
    return W.expr[-sub(b,v,x)][2]


def main():
    setup('certs/narrow/walk.lk')
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    Z,O=W.Z,W.O
    Q=V(97)
    param=[*vs(80,4),Q,V(85),V(86)]
    b0,u,K,N=vs(1100,4)
    T,W0,Vmax=vs(1300,3)
    args=param+[b0,u,K,N,T,W0,Vmax]
    s=suc(b0)
    M=mul(suc(u),twice(mul(s,s)))
    base,env=vs(1610,2)
    # Stream all rows for each list without including the number of lists in T.
    def code(t,b):return R(add(mul(env,base),t),twice(suc(b)))
    p0=at(specialize.copy('narrow/means',code),*args)
    hs=[]
    for _ in range(21):
        _,f,_=W.expr[p0.f]
        hs.append(-f)
        p0=use(p0,hyp(-f))
    assert not W.masks[abs(conj(*hs))]& (W.masks[base]|W.masks[env])
    available=gen(env,at(gen(base,p0),T))
    print('sample',W.total_lines,flush=True)
    # The only arithmetical premises connecting adjacent levels refer to
    # histories of pairs of totals. The choice need not have been good.
    J,B,D0,i,p,q,w,t,z,a,b,c,d,e,f,X,Y,U,V2=vs(1612,19)
    def key(i,p):return add(mul(i,B),p)
    def ok(i,p):return R(key(i,p),Z)
    def diff(i,p,a,b):return R(key(i,p),suc(twice(add(mul(a,D0),b))))
    def estimates(i,p,w,t):
        word=unpack_exists(-W.expr[-available.f][2],w)
        row=unpack_all(word,t)
        can,g=W.expr[row][1:]
        return sub(-can,env,key(i,p)),sub(g,env,key(i,p))
    def ready(i,p,t):return estimates(i,p,w,t)[0]
    def path(i,p,w,t,x,y):
        th=unpack_exists(unpack_exists(estimates(i,p,w,t)[1],x),y)
        first,rest=W.expr[-th][1:]
        second=-W.expr[rest][1]
        return AND(-first,second)
    def cost(i):return mul(i,twice(mul(M,W0)))
    def target(i,a,b):return LE(mul(s,a),add(mul(s,b),cost(i)))
    values=[(a,D0),(b,D0)]
    def bound(i,p):
        return every(values,IF(diff(i,p,a,b),target(i,a,b)))
    def witness(i):return Bex(p,B,AND(ok(i,p),bound(i,p)))
    def matches(i,p,w):
        old=some([(c,D0),(d,D0),(e,D0),(f,D0)],
            conj(diff(i,p,c,d),diff(i,p,e,f),EQ(X,add(c,e)),EQ(U,add(d,f))))
        paired=every([(X,Q),(Y,Q),(U,Q),(V2,Q)],chain(path(i,p,w,t,X,Y),path(i,p,w,z,U,V2),
            conj(EQ(a,Y),EQ(b,V2),old)))
        return some([(t,T),(z,T)],paired)
    def advance(i,p):
        step=every(values,IF(diff(suc(i),q,a,b),matches(i,p,w)))
        return Ball(w,N,Bex(q,B,AND(ok(suc(i),q),step)))
    zero=Bex(p,B,AND(ok(Z,p),every(values,IF(diff(Z,p,a,b),LE(a,b)))))
    moves=every([(i,J),(p,B)],IF(ok(i,p),AND(Ball(t,T,ready(i,p,t)),advance(i,p))))
    def I(i):return IF(LE(i,J),witness(i))
    _,_,derive=setup_normal([M,s])
    la,lb=hyp(LT(a,D0)),hyp(LT(b,D0))
    def first(lp,data):
        valid,init=split(data)
        eq=law(init,a,la,b,lb,hyp(diff(Z,p,a,b)))
        th=le_le(P.scale(s,eq),D.in_sum(mul(s,b),cost(Z)))
        entry=intro_all(values,intro(diff(Z,p,a,b),th))
        return give(witness(Z),p,lp,pair(valid,entry))
    initial=intro(LE(Z,J),get(hyp(zero),p,first))
    hi=hyp(LE(suc(i),J))
    inside=lt_le(at(D.gt,i),hi)
    ih=use(hyp(I(i)),weak_lt(inside))
    def stage(lp,g):
        valid,before=split(g)
        rows,update=split(law(hyp(moves),i,inside,p,lp,valid))
        def thin(lw,allrows):
            def next0(lq,out):
                valid0,alignment=split(out)
                rel=diff(suc(i),q,a,b)
                matched=law(alignment,a,la,b,lb,hyp(rel))
                def both(lt,lz,match):
                    def row(t,lt):return law(allrows,t,lt,inst(rows,t,lt))
                    def one(lx,ly,first):
                        h0,h1,up,_=split(first,4)
                        def other(lu,lv,second):
                            k0,k1,_,down=split(second,4)
                            eq1,eq2,old=split(law(match,X,lx,Y,ly,U,lu,V2,lv,pair(h0,h1),pair(k0,k1)),3)
                            def previous(lc,ld,le,lf,info):
                                cd,ef,ex,eu=split(info,4)
                                c0=law(before,c,lc,d,ld,cd)
                                c1=law(before,e,le,f,lf,ef)
                                def scale(eq):return P.scale(s,same_le(eq))
                                two=twice(O)
                                total=derive(mul(two,mul(s,a)),mul(two,add(mul(s,b),cost(suc(i)))),
                                      scale(eq1),scale(eq1),up,scale(ex),c0,c1,
                                      scale(flip(eu)),down,scale(flip(eq2)),scale(flip(eq2)))
                                return cancel_times(at(D.zgt,O),total)
                            return wrap_ex(old,[c,d,e,f],previous)
                        return wrap_ex(row(z,lz),[U,V2],other)
                    return wrap_ex(row(t,lt),[X,Y],one)
                result=wrap_ex(matched,[t,z],both)
                info=intro_all(values,intro(rel,result))
                return give(witness(suc(i)),q,lq,pair(valid0,info))
            return get(inst(update,w,lw),q,next0)
        return get(at(available,key(i,p)),w,thin)
    step=intro(hi.f,get(ih,p,stage))
    out=use(at(induction(i,I(i),initial,step),J),pa(15,J))
    result=gens([J,B,D0],intros([zero,moves],out))
    W.finish(gens(args,intros(hs,result)))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main()
