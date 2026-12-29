"""Supply the actual first design's seed length, clock, output denominator
and mask ranges. The call site is proof/wiring/constantframe.py, specialized
to the precision chosen in proof/periods/plan175.py.
"""
from common import *
from leanless.scale import doublings as dbl,squares as sq,mul_le
from leanless.clock import law
from leanless.tiny import vs,some
from leanless.consumers import dy,open0
from leanless import three_trees as trio, localtree, interval, sampler, consumers, anchor_tree
import reuse,sys


def climb(pos,k):
    x=D.data(pos)[1]
    result=pa(15,x)
    for _ in range(k):
        x=D.data(pos)[1]
        result=le_le(result,D.factor(pos,x))
        pos=L(pa(9,x),D.mul_l(pos,pos))
    return result


def repeat(bound,k):
    for _ in range(k):bound=mul_le(bound,bound)
    return bound


def budget(h,B,U,m,t,q,J):
    Z,O=W.Z,W.O
    x=twice(t)
    c=sq(x,9)
    H=add(h,dbl(O,512))
    R0=sq(q,5)
    M=mul(R0,q)
    a=sq(M,21)
    n=mul(a,sq(M,22))
    length=mul(add(twice(dbl(O,20)),twice(twice(dbl(O,20)))),J)
    square=reuse.copy('capacity/square')
    axes=[h,B,U,m]
    frame,_=open0(at(square,*axes),4)
    facts=list(map(hyp,frame))
    other=[LT(Z,h),LE(x,h),dy(q),LE(q,sq(h,11)),LE(J,h),LE(c,q)]
    ph,small,dq,upper,short,cheap=map(hyp,other)
    pq=proj(dq,0)
    # First extend the radix by twenty squarings, leaving the height fixed.
    phb=lt_trans(facts[0],H0(flip(facts[1]),at(D.gt,m)))
    positive=ph
    for _ in range(20):
        h,b,u,r=axes
        phb=lt_trans(D.mul_lt(phb,positive),D.mul_l(proj(facts[2],0),phb))
        t0=D.data(positive)[1]
        positive=L(pa(9,t0),D.mul_l(positive,positive))
        facts=split(law(square,*axes,*facts),4)
        axes=[h,mul(b,b),mul(u,u),add(mul(b,r),r)]
    product=reuse.copy('capacity/product')
    def multiply(p,q):
        s,t=[D.data(proj(j,0))[1] for j in (p,q)]
        return use(at(use(at(product,s),p),t),q)
    big=dq
    for _ in range(5):big=multiply(big,big)
    dyM=multiply(big,dq)
    lo=mul_le(pa(15,R0),climb(pq,5))
    lo=le_le(lo,repeat(upper,6))
    pos=ph
    for _ in range(17):
        i=D.data(pos)[1]
        pos=L(pa(9,i),D.mul_l(pos,pos))
    nb=le_lt(le_le(lo,climb(pos,3)),phb)
    ready=law(reuse.copy('permutations/seedlength'),*axes,J,M,*facts,dyM,short,nb)
    pattern=-W.expr[ready.f][1]
    fst=use(ready,hyp(pattern))
    *tframe,dn,height,room,tape=split(fst,8)
    for _ in range(23):
        hh,b,u,r=axes
        axes=[twice(hh),mul(b,b),sq(u,2),add(mul(b,r),r)]
    assert dn.f==dy(n)
    uppern=law(reuse.copy('summation/seedcost'),h,q,ph,pq,upper)
    shift=D.in_sum(h,dbl(O,512))
    enough=le_le(uppern,repeat(shift,42))
    roomc=repeat(le_le(small,shift),9)
    limit=D.bounded_succ(le_le(cheap,climb(pq,8)))
    return (n,c,[*frame,*other,pattern],[*map(hyp,frame),proj(dn,0),enough,roomc],
            axes,tframe,height,room,tape,length,suc(sq(q,8)),R0,limit)


H0=H

def finish(tot,laws,graph,independent=False):
    t,l,source=split(anchor_tree.finish(tot,laws,graph,trio.integrate,independent),3)
    h,B,U,m,t0,q,J=inputs=vs(2940,7)
    n,c,tests,pre,axes,tframe,height,room,tape,length,big,R0,limit=budget(*inputs)
    theorem=law(source,h,B,U,m,n,c,*pre)
    print('first design',W.total_lines,len(W.expr),flush=True)
    variables=vs(2446,9)
    if independent:
        existence,for_all=split(theorem)
        N,S,cap=vs(2470,3)
        word=V(2950)
        _,a,scope=W.expr[tape.f]
        clock=[sub(-f,a,word) for f in W.expr[-scope][1:]]
        lw,trace=map(hyp,clock)
        arithmetic,rule=open0(at(for_all,*variables),1)
        uniform,shared=split(at(rule,N,S,cap))
        local,ready=open0(at(shared,*axes,word,length,big,q,R0),12)
        derived=apply(ready,*tframe,height,lw,room,trace,limit)
        observed=gens([N,S,cap],pair(uniform,intros(local,derived)))
        arbitrary=gens([word,*variables],intros([*clock,*arithmetic],observed))
        return pack(t,l,gens(inputs,intros(tests,pack(tape,existence,arbitrary))))
    body=theorem.f
    binds=[]
    for a in variables:
        _,y,raw=W.expr[body]
        assert a==y
        index=-W.expr[-raw][1]
        binds.append((a,W.expr[index][2]))
        body=-W.expr[-raw][2]
    N,S,cap=vs(2470,3)
    word=V(2950)
    def clock(lw,trace):
        def supplied(*args):
            *limits,data=args
            flags,general=split(data)
            uniform,shared=split(at(general,N,S,cap))
            use3=at(shared,*axes,word,length,big,q,R0)
            local,ready=open0(use3,12)
            done=apply(ready,*tframe,height,lw,room,trace,limit)
            adapted=gens([N,S,cap],pair(uniform,intros(local,done)))
            result=pair(flags,adapted)
            return intro_exists(some(binds,result.f),list(zip(variables,limits)),result)
        selected=wrap_ex(theorem,variables,supplied)
        value=pair(trace,selected)
        return give(Bex(word,mul(axes[1],axes[2]),value.f),word,lw,value)
    out=get(tape,word,clock)
    return pack(t,l,gens(inputs,intros(tests,out)))


def main():
    for module in (sampler,localtree,consumers):module.R=trio.tagged
    if sys.argv[1:]==['separate']:
        localtree.main(13,True,lambda t,l,g:finish(t,l,g,True),'anchor_separate',trio.index)
    else:
        localtree.main(13,True,finish,'anchor_paid',trio.index)


if __name__=='__main__':
    sys.setrecursionlimit(600000)
    main()
