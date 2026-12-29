"""Combine the frame, repeated simultaneous thinning, numerical loss and 16 jumps."""
from common import *
from leanless.tiny import vs,some,every,many
from leanless.clock import law
from leanless.scale import doublings,squares
from leanless.jump import reiterate
from proof.library.large_normal import setup_normal
import polynomial as P
import reuse
import sys


def unbox(th):
    op,x,b=W.expr[th]
    assert op=='E'
    _,nt,nf=W.expr[-b]
    op0,x0,t=W.expr[-nt]
    assert op0=='<' and x0==x
    return (x,t),-nf


def prod(px,py):return D.L(pa(9,D.data(px)[1]),D.mul_l(px,py))


def run(r,m,j,c,L,pm,profit,rows,B,D0,large):
    # i counts product factors, p is a state in a single factor.
    i,w,v,p,a,b=vs(1730,6)
    K=doublings(O,16)
    def tag(i,w):return add(mul(i,L),w)
    def good(i,w):return R(Z,tag(i,w))
    lower=at(D.gt,O)
    for k in range(1,64):
        d=doublings(O,k)
        lower=lt_le(lower,D.in_sum(d,d))
    low=lt_le(lower,large)
    positive=lt_trans(pa(6),low)
    size=LE(suc(i),K)
    lw=hyp(LT(w,L))
    start=good(i,w)
    pos=hyp(LT(Z,w))
    source=law(rows,L,w,L,positive,pos,positive,pa(15,L),weak_lt(lw),pa(15,L))
    # Read off the concrete auxiliary tape bounds and the two local conditions.
    box=[]
    th=source.f
    for _ in range(6):
        entry,th=unbox(th)
        box.append(entry)
    *frame,select=split(hyp(th),10)
    high=at(select,tag(i,w),j,B,D0)
    _,neginit,rest=W.expr[high.f]
    _,negmove,out=W.expr[rest]
    # The first argument of the oracle is positive in the thinning protocol.
    def local(x,y):
        z=add(tag(i,w),x)
        return R(suc(add(mul(z,z),x)),y)
    cell=add(mul(j,B),p)
    ok=local(cell,Z)
    edge=local(cell,suc(twice(add(mul(a,D0),b))))
    attained=some([(a,D0),(b,D0)],AND(edge,EQ(a,add(b,v))))
    report=Bex(v,L,AND(good(suc(i),v),OR(EQ(v,Z),attained)))
    output=Ball(p,B,IF(ok,report))
    mechanics=every(box,chain(*[f.f for f in frame],conj(-neginit,-negmove,output)))
    # Zero oscillation persists. In the positive case the local data refer
    # to every possible word. Choosing a word is an internal part of the proof.
    local_step=AND(IF(EQ(Z,w),good(suc(i),Z)),IF(pos.f,mechanics))
    protocol=All([i,w],chain(size,lw.f,start,local_step))
    zero,nonzero=split(law(hyp(protocol),i,w,hyp(size),lw,hyp(start)))
    coeff=mul(twice(j),m)
    bound=mul(coeff,w)
    goal=Bex(v,L,AND(good(suc(i),v),LE(mul(r,v),bound)))
    def empty(eq):
        return give(goal,Z,positive,pair(use(zero,eq),left(flip(pa(9,r)),pa(5,bound))))
    def proceed(pw):
        ready=use(nonzero,pw)
        def supplied(*data):
            *limits,facts=data
            *base,avail=split(facts,10)
            inputs=apply(many(ready,*[(x,t) for (x,_),t in zip(box,limits)]),*base)
            init,moves,readout=split(inputs,3)
            exists=law(avail,tag(i,w),j,B,D0,init,moves)
            def got(lp,data):
                valid,control=split(data)
                answer=law(readout,p,lp,valid)
                def report0(lv,claim):
                    gg,choice=split(claim)
                    zero0=left(flip(pa(9,r)),pa(5,bound))
                    easy=left(lift(flip(hyp(EQ(v,Z))),lambda x:mul(r,x)),zero0)
                    def hit(la,lb,g):
                        rel,eq=split(g)
                        limit=law(control,a,la,b,lb,rel)
                        norm,_,_=setup_normal()
                        cost=mul(j,twice(mul(m,w)))
                        below=left(trans(lift(eq,lambda x:mul(r,x)),pa(14,r,b,v)),limit)
                        bad=hyp(LT(cost,mul(r,v)))
                        strict=D.add_l(mul(r,b),bad)
                        return right(norm(cost,bound),prove_by_contra(bad.f,strict,below))
                    out=cases(choice,easy,wrap_ex(hyp(attained),[a,b],hit))
                    return give(goal,v,lv,pair(gg,out))
                return get(answer,v,report0)
            return get(exists,p,got)
        return wrap_ex(source,[x for x,_ in box],supplied)
    one_step=D.with_le(pa(5,w),proceed,empty)
    step=gens([i,w],intros([size,lw.f,start],one_step))
    first=hyp(good(Z,O))
    end=reiterate(r,m,j,c,L,pm,profit,pair(low,first),step,good)
    return intros([first.f,protocol],end)


def main():
    global O,Z
    from concrete import logarithm
    setup('certs/narrow/product.lk')
    W.subst_lemma=cache(W.subst_lemma)
    O,Z=W.O,W.Z
    P.init()
    total,laws,decay=split(reuse.copy('narrow/decay'),3)
    print('decay',W.total_lines,flush=True)
    h,A,U,b,X=vs(1580,5)
    frame=at(reuse.copy('narrow/frame_walk'),h,A,U,b)
    print('walk',W.total_lines,flush=True)
    hypotheses=[]
    for _ in range(4):
        cond=-W.expr[frame.f][1]
        hypotheses.append(cond)
        frame=use(frame,hyp(cond))
    u=V(1532)
    n,j,c,B,D0=vs(1740,5)
    H=add(h,doublings(O,512))
    L=squares(H,46)
    r=suc(u)
    m=mul(r,twice(mul(r,r)))
    pr=at(D.zgt,u)
    pm=prod(pr,twice_pos(prod(pr,pr)))
    def operate(lx,lu,data):
        budget,rows=split(data)
        floor,low,high=split(budget,3)
        hs=[LT(Z,n),logarithm()(n,j),LE(n,squares(H,42)),LE(c,squares(H,9))]
        profit,room=split(law(decay,r,H,n,j,c,floor,low,high,*map(hyp,hs)))
        enough=le_le(floor,le_le(D.factor(pr,r),pa(15,mul(r,r))))
        p=prod(pr,pr)
        for k in range(1,3):
            enough=le_le(enough,D.factor(p,D.data(p)[1]))
            p=prod(p,p)
        enough=le_le(enough,low)
        p=lt_le(p,low)
        for k in range(46):
            enough=le_le(enough,D.factor(p,D.data(p)[1]))
            p=prod(p,p)
        applied=run(r,m,j,c,L,pm,profit,rows,B,D0,enough)
        result=gens([n,j,c,B,D0],intros(hs,pair(room,applied)))
        obj=pair(budget,result)
        box=[(X,twice(mul(U,squares(twice(O),512)))),(u,H)]
        return intro_exists(some(box,obj.f),[(X,lx),(u,lu)],obj)
    out=wrap_ex(frame,[X,u],operate)
    W.finish(pack(total,laws,gens([h,A,U,b],intros(hypotheses,out))))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main()
