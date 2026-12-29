"""An exact prefix sum up to H^256 or H^192 at the two respective log thresholds.
Bring in the previously proved height-to-capacity result and all the
literal levels, then eliminate the capacity guards from the conclusion.
"""
from leanless.orbit.logspace import *


def weights(A,K,small):
    t,v,x,y=map(V,[1550,1560,1570,1571])
    total,bound,unique=given([A0(t,E(v,R(t,v))),All([t,x],IF(R(t,x),LE(x,K))),
                               All([t,x,y],chain(R(t,x),R(t,y),EQ(x,y)))])
    seen=hyp(R(t,v))
    fits=le_lt(use(at(bound,t,v),seen),small)
    g=Bex(v,A,R(t,v))
    first=gen(t,unpack(at(total,t),v,lambda pr:give(g,v,fits,pr)))
    second=gen(t,intro_all([(x,A)],at(bound,t,x)))
    third=gen(t,intro_all([(x,A),(y,A)],at(unique,t,x,y)))
    return (total,bound,unique),(first,second,third)


A0=A


def run(short=False):
    depth=9 if short else 11
    start('weights')
    W.out.name=path('weights')
    O,Z=W.O,W.Z
    X,H,u,B,m,N,K=vs(1900,7)
    cap=hyp(LE(K,squares(H,16)))
    raw=specialize.copy('capacity',R,directory=ROOT)
    conditions,frame=open_n(at(raw,X,H),3)
    counter=specialize.copy('frame',R,directory=ROOT)
    stats('counter')
    h=aux_height(u)
    arguments=[]
    def use_frame(lu,lb,lm,data):
        ample,base,dy,rk,pos,one,limit,span,inside=split(data,9)
        pp=pos
        for _ in range(depth):pp=product(pp,pp)
        fits=le_lt(P.scale(squares(h,depth),cap),limit)
        small=le_lt(D.factor(pp,K),fits)
        qs,steps=weights(B,K,small)
        arguments.extend(qs)
        length=hyp(LE(N,length_bound(H,short)))
        result=apply(at(counter,h,B,X,m,N,K),ample,base,dy,rk,one,*steps,pos,fits,le_le(length,span))
        sums=gen(N,intro(length.f,result))
        block=pack(inside,small,sums)
        box=[(u,H),(B,X),(m,suc(B))]
        return put(some(box,block.f),[(u,lu),(B,lb),(m,lm)],block)
    out=wrap_ex(frame,[u,B,m],use_frame)
    finish(close([X,H,K],conditions+[cap]+arguments,out))


if __name__=='__main__':
    packed.install()
    import sys
    run('--short' in sys.argv)
