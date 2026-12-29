"""Write individual plain LK certificates. Run from lk/ with python3 -m leanless.primitive."""
from pathlib import Path
from common import *
from proof.library.large_normal import setup_normal
import polynomial as P
import check as C
import sys


def vs(n):
    return [V(i) for i in range(80, 80+n)]


def band(a,b,epsilon):
    return LE(a,add(b,epsilon)),LE(b,add(a,epsilon))


def end(xs, hs, proof):
    return gens(xs, intros([p.f for p in hs], proof))


def four(x):
    return twice(twice(x))


def rounding():
    """q scales the actual averages, d bounds the shift discrepancy, t is the joint mean."""
    q,d,t,x,y,z,p,u,v = xs = vs(9)
    _,_,derive = setup_normal()
    rounded = [band(twice(mul(q,a)),twice(b),q) for a,b in [(p,x),(u,y),(v,z)]]
    hs = list(map(hyp, [LT(twice(four(d)),q),*band(x,t,d),
                          *band(twice(t),add(y,z),twice(d)), *sum(rounded,())]))
    price,*facts = hs
    two = twice(W.O)
    def side(i,a,b):
        err = hyp(LT(add(b,two),a))
        gap = D.discard(add(b,two),a,err)
        wrong = derive(q,twice(four(d)), P.scale(twice(q), gap), pa(5,q),
               *([facts[i]]*4), *([facts[2+i]]*2), *([facts[4+i]]*2),
               facts[7-i],facts[9-i])
        return prove_by_contra(err.f,price,wrong)
    left0,right0 = twice(p),add(u,v)
    return end(xs,hs,pair(side(0,left0,right0),side(1,right0,left0)))


def shared_join():
    """The two parent translates sum exactly to the two child counts."""
    q,d,x,x1,y,z,p,u,v = xs = vs(9)
    _,_,derive = setup_normal()
    rounded = [band(twice(mul(q,a)),twice(b),q) for a,b in [(p,x),(u,y),(v,z)]]
    hs = list(map(hyp,[LT(d,q),EQ(add(x,x1),add(y,z)),*band(x,x1,d),*sum(rounded,())]))
    price,match,*facts=hs
    two=twice(W.O)
    def side(i,a,b):
        err=hyp(LT(add(b,two),a))
        gap=D.discard(add(b,two),a,err)
        shift=same_le(match if i==0 else flip(match))
        twice0=derive(twice(q),twice(d),P.scale(twice(q),gap),
                     shift,shift,facts[i],facts[i],facts[2+i],facts[2+i],facts[5-i],facts[7-i])
        return prove_by_contra(err.f,twice_lt(price),twice0)
    return end(xs,hs,pair(side(0,twice(p),add(u,v)),side(1,add(u,v),twice(p))))


def pascal():
    """w=m-j+1, A=C(m,j-1), B=C(m,j); the increment is at least B/(4r)."""
    r,m,j,w,a,b = xs = vs(6)
    rr = mul(r,r)
    f = four(r)
    hs = list(map(hyp,[LT(W.Z,w),LE(w,m),LE(m,mul(r,rr)),
             LE(add(four(w),rr),four(j)),EQ(mul(w,a),mul(j,b))]))
    pos,cap,size,diff,ratio = hs
    _,_,derive = setup_normal()
    gap = derive(mul(suc(f),w),mul(f,j),cap,size,P.scale(r,diff))
    _,adj,_ = setup_normal()
    more = le_le(P.scale(b,gap),adj(P.scale(f,same_le(flip(ratio))),
                                   mul(b,mul(f,j)),mul(w,mul(f,a))))
    out = cancel_times(pos,adj(more,mul(w,mul(suc(f),b)),mul(w,mul(f,a))))
    return end(xs,hs,out)


def oscillation():
    """Each step may pair two cosets in either order."""
    a,b,c,d,p,q,bound,e = xs = vs(8)
    _,_,derive = setup_normal()
    def close0(t,x,y):
        return band(twice(t),add(x,y),e)
    hs = list(map(hyp,[*close0(p,a,b),*close0(q,c,d)]))
    def matched(x,y):
        return conj(*band(a,x,bound),*band(b,y,bound))
    switch = hyp(OR(matched(c,d),matched(d,c)))
    def side(g):
        ac,ca,bd,db = split(g,4)
        def go(x,y,j,k,u,v):
            wrong = hyp(LT(add(y,add(bound,e)),x))
            return prove_by_contra(wrong.f,wrong,
                cancel_times(at(D.zgt,W.O),derive(mul(twice(W.O),x),mul(twice(W.O),add(y,add(bound,e))),
                    j,k,u,v)))
        return pair(go(p,q,hs[0],hs[3],ac,bd),go(q,p,hs[2],hs[1],ca,db))
    return end(xs,[*hs,switch],cases(switch,side(hyp(matched(c,d))),side(hyp(matched(d,c)))))


def write(name):
    target=Path('certs/narrow')/(name+'.lk')
    target.parent.mkdir(exist_ok=True,parents=True)
    setup(str(target))
    P.init()
    thm=globals()[name]()
    W.finish(thm)
    g,*_=C.read(str(target.with_suffix('.goal')))
    _,lines,ind,syntax=C.read(str(target),g)
    print(name,lines,'inferences,',ind,'inductions,',syntax,'symbols',target.stat().st_size,'bytes')


if __name__ == '__main__':
    sys.setrecursionlimit(40000)
    for name in sys.argv[1:] or ['rounding','pascal','oscillation','shared_join']:
        write(name)
