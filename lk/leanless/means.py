"""Replace shifted discrepancy histories by actual paired and selected totals."""
from common import *
from leanless import linear as A, tiny as Y, choices as C
from leanless.tiny import some,every,vs,ors
from leanless.clock import law
import polynomial as P
import reuse


def begin():
    global h,rad,U,m,Q,L,T,Vmax,width,rows,Z,O,ltQ,acc,pairs,chosen,r,i,x,c,y,d,a,b
    C.begin('certs/narrow/means.lk')
    h,rad,U,m,Q,L,T=Y.params()
    Vmax,width,rows=C.Vmax,C.width,C.rows
    Z,O=W.Z,W.O
    Y.broom=Y.qroom
    ltQ=Y.bpos=lt_trans(pa(6),hyp(LT(O,Q)))
    r,i,x,c,y,d,a,b=vs(1400,8)
    acc=Y.History(lambda *args:C.step(r,*args),1170,True)
    pairs=Y.History(lambda *args:payment(False,*args),1410,True)
    chosen=Y.History(lambda *args:payment(True,*args),1420,True)


def payment(select,i,x,a,y,d):
    u,v=vs(1303,2)
    if select:
        def side(bit):
            return AND(A.isdigit(y,x,bit),EQ(d,add(a,u if bit else v)))
        priority=OR(side(False),side(True))
    else:priority=AND(OR(A.isdigit(y,x,False),A.isdigit(y,x,True)),EQ(d,add(a,add(u,v))))
    return some([(u,Vmax),(v,Vmax)],AND(C.value(r,i,u,v),priority))


def limit(i):return twice(mul(Vmax,i))


def claim(i,x,c,a,b):
    return conj(pairs.run(Z,i,x,a),chosen.run(Z,i,x,b),LE(a,limit(i)),LE(b,mul(Vmax,i)),
                EQ(add(c,a),add(mul(i,width),twice(b))))


def result(i,x,c):return some([(a,Q),(b,Q)],claim(i,x,c,a,b))


def conversion():
    yd=[(y,Q),(d,Q)]
    ly,ld=hyp(LT(y,Q)),hyp(LT(d,Q))
    def guards(j):return LT(j,suc(h)),LT(limit(j),Q)
    def I(j):
        return chain(*guards(j),every(yd,IF(acc.run(Z,j,y,d),result(j,y,d))))
    def close(j,p):
        return intros(guards(j),intro_all(yd,intro(acc.run(Z,j,y,d),p)))
    yz,dz=split(law(proj(inst(acc.zero,Z,ltQ),1),y,ly,d,ld,hyp(acc.run(Z,Z,y,d))))
    def empty(run):
        return rw(flip(yz),lambda t:run.run(Z,Z,t,Z),proj(inst(run.zero,Z,ltQ),0))
    bal=C.balance(add(d,Z),add(mul(Z,width),twice(Z)),dz)
    first=pack(empty(pairs),empty(chosen),pa(5,limit(Z)),pa(5,mul(Vmax,Z)),bal)
    base=close(Z,intro_exists(result(Z,y,d),[(Z,ltQ),(Z,ltQ)],first))
    hi,room=map(hyp,guards(suc(i)))
    li=use(at(D.pred,i,h),hi)
    small=P.scale(Vmax,weak_lt(at(D.gt,i)))
    below=le_lt(plus_bounds(small,small),room)
    prior=apply(hyp(I(i)),lt_trans(li,at(D.gt,h)),below)
    old=hyp(acc.run(Z,suc(i),y,d))
    def edge(lx,lc,g):
        path,step=split(g)
        sign,opts=split(step)
        u,v=vs(1430,2)
        def options(lu,lv,p):
            val,h1,h0=split(p,3)
            def got(la,lb,f):
                pp,ps,l1,l2,e=split(f,5)
                aa=add(a,add(u,v))
                lim=add(mul(Vmax,i),Vmax)
                eq=D.succmul(Vmax,i)
                next_lim=C.adj(plus_bounds(plus_bounds(l1,weak_lt(lu)),weak_lt(lv)),aa,twice(lim))
                upper=right(lift(flip(eq),twice),next_lim)
                va=le_lt(upper,room)
                pay0=intro_exists(payment(False,i,x,a,y,aa),[(u,lu),(v,lv)],pair(val,pair(sign,refl(aa))))
                total=law(pairs.more,i,li,Z,ltQ,x,lx,a,la,y,ly,aa,va,pp,pay0)
                def choose(bit):
                    w,lw=(u,lu) if bit else (v,lv)
                    bb=add(b,w)
                    digit=hyp(A.isdigit(y,x,bit))
                    more=use(h1 if bit else h0,digit)
                    exact=C.balance(add(d,aa),add(mul(suc(i),width),twice(bb)),e,more)
                    bd=right(flip(eq),plus_bounds(l2,weak_lt(lw)))
                    vb=le_lt(le_le(bd,D.in_sum(mul(Vmax,suc(i)),mul(Vmax,suc(i)))),room)
                    other=AND(A.isdigit(y,x,not bit),EQ(bb,add(b,v if bit else u)))
                    pay=intro_exists(payment(True,i,x,b,y,bb),[(u,lu),(v,lv)],
                             pair(val,ors(pair(digit,refl(bb)),other,not bit)))
                    selection=law(chosen.more,i,li,Z,ltQ,x,lx,b,lb,y,ly,bb,vb,ps,pay)
                    return intro_exists(result(suc(i),y,d),[(aa,va),(bb,vb)],
                              pack(total,selection,upper,bd,exact))
                return cases(sign,choose(False),choose(True))
            return wrap_ex(law(prior,x,lx,c,lc,path),[a,b],got)
        return wrap_ex(opts,[u,v],options)
    step=close(suc(i),wrap_ex(law(acc.less,i,li,Z,ltQ,y,ly,d,ld,old),[x,c],edge))
    return gen(r,induction(i,I(i),base,step))


def main(test=False):
    begin()
    conv=conversion()
    print('conversion',W.total_lines,flush=True)
    if test:
        W.finish(gens([h,rad,U,m,Q,Vmax,width],intros([*Y.frame,Y.qroom.f,LT(O,Q)],conv)))
        return
    b0,u,K,N=vs(1100,4)
    s=suc(b0)
    d0=suc(u)
    M=mul(d0,twice(mul(s,s)))
    J=add(M,mul(d0,suc(s)))
    cap=add(J,suc(suc(twice(M))))
    C0=mul(M,suc(suc(s)))
    k=twice(width)
    guards=[*Y.assumptions(),LT(O,Q),LE(cap,L),LT(K,suc(Q)),Y.read(T,u,K),
               LT(N,suc(Q)),Y.read(T,M,N),LT(N,Q),LT(Z,width),LE(mul(k,twice(rows)),K),LT(mul(C0,k),Q)]
    extra=LT(limit(M),Q)
    variables=[*Y.params(),b0,u,K,N,rows,width,Vmax]
    all0=apply(at(reuse.copy('narrow/choices'),*variables),*map(hyp,guards))
    mh=le_le(le_le(D.in_sum(M,mul(d0,suc(s))),D.in_sum(J,suc(suc(twice(M))))),
             le_le(hyp(LE(cap,L)),Y.ht))
    ltM=D.bounded_succ(mh)
    word=V(1000)
    j=V(1202)
    ready=hyp(Ball(j,M,C.valid(r,j)))
    lr=hyp(LT(r,rows))
    def got_word(lw,f):
        low=lt_trans(lw,hyp(LT(N,Q)))
        def got_c(lc,p):
            path,up,down=split(p,3)
            sums=law(conv,r,M,ltM,hyp(extra),word,low,c,lc,path)
            def totals(la,lb,data):
                tot,sel,_,_,e=split(data,5)
                left0=mul(s,twice(b))
                right0=mul(s,a)
                error=twice(mul(M,width))
                e0=lift(e,lambda q:mul(s,q))
                bound=C.derive(left0,add(right0,error),up,same_le(flip(e0)))
                rev=C.derive(right0,add(left0,error),down,same_le(e0))
                out=pack(tot,sel,bound,rev)
                return intro_exists(some([(a,Q),(b,Q)],out.f),[(a,la),(b,lb)],out)
            return wrap_ex(sums,[a,b],totals)
        claim=intro_all([(r,rows)],intro(ready.f,get(law(f,r,lr,ready),c,got_c)))
        return give(Bex(word,N,claim.f),word,lw,claim)
    W.finish(gens(variables,intros(guards+[extra],get(all0,word,got_word))))


if __name__=='__main__':
    import sys
    main(len(sys.argv)>1)
