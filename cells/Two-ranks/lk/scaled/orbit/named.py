"""An existential padding witness for the 512-level counter.

For positive X with log H obtain a positive Y with log at least d*H.
Compose that theorem with itself eight times, each time squaring d.
Only the first proof uses a term for the square of the input.
"""
from leanless.orbit.logspace import *


def threshold():
    # Rewrite (((1+1)^2)^2 ... ) after five squarings as 32 doublings
    # of 1, then lift three more times to match the capacity hypothesis.
    O=W.O
    eq=flip(combine(pa(14,O,O,O),lift(pa(10,O),twice)))
    for k in (1,2,4,8,16):
        v=doublings(O,k)
        times=pa(10,v)
        for j in range(k):
            z=doublings(O,j)
            times=trans(flip(pa(11,v,z,twice(O))),lift(times,lambda x:mul(x,twice(O))))
        eq=trans(lift(eq,lambda z:mul(z,z)),times)
    for _ in range(3):eq=lift(eq,lambda z:mul(z,z))
    return eq


def pad():
    start('jump')
    W.out.name=path('jump')
    import lengths as lg
    lg.setup_lengths()
    O,Z=W.O,W.Z
    X,H,y,z,n,j,Y,T,V0,w,U,b=vs(1940,12)
    px,lx=given([LT(Z,X),R(X,H)])

    def item(mult,t,v,pt,lv,fv,amount):
        body=AND(LT(Z,U),AND(R(U,b),LE(mul(mult,H),b)))
        goal=E(U,Bex(b,U,body))
        inner=W.sub(W.expr[goal][2],U,t)
        return choose(goal,t,give(inner,v,lv,pack(pt,fv,amount)))

    d=twice(O)
    square=mul(X,X)
    py=product(px,px)
    def first(ly,g):
        value=proj(g,0)
        low,_=lg.product_bounds(px,px,lx,lx,value)
        times=D.combine(distribute_right(O,O,H),lift(eq1(H),lambda t:add(t,mul(O,H))),
                        lift(eq1(H),lambda t:add(H,t)))
        return item(d,square,y,py,ly,value,left(flip(times),low))
    init=get(law(lg.total,square,py),y,first)
    step=close([X,H],[px,lx],init)
    for _ in range(8):
        def extend(ly,data):
            pt,ft,low=split(data,3)
            def follow(lz,tail):
                pv,fv,bound=split(tail,3)
                amt=le_le(left(flip(pa(11,d,d,H)),P.scale(d,low)),bound)
                return item(mul(d,d),V0,z,pv,lz,fv,amt)
            result=law(step,T,w,pt,ft)
            return unpack(result,V0,lambda g:get(g,z,follow))
        out=unpack(law(step,X,H,px,lx),T,lambda g:get(g,w,extend))
        step=close([X,H],[px,lx],out)
        d=mul(d,d)

    v=suc(n)
    pv=at(D.zgt,n)
    Q=twice(v)
    def source(lj,entry):
        lv=proj(entry,0)
        lq=proj(law(lg.step,v,j,lv),0)
        def done(lh,final):
            pos,logh,bound=split(final,3)
            enough=right(pa(12,suc(j),d),D.factor(at(D.zgt,j),d))
            pd=twice_pos(pa(6))
            for _ in range(8):pd=product(pd,pd)
            small=D.factor(pd,suc(j))
            data=pack(lv,pos,logh,le_le(left(threshold(),enough),bound),le_le(small,bound))
            high=give(Bex(H,Y,data.f),H,lh,data)
            start_j=give(Bex(j,v,high.f),j,lj,high)
            return choose(E(Y,start_j.f),Y,start_j)
        result=law(step,Q,suc(j),twice_pos(pv),lq)
        return unpack(result,Y,lambda g:get(g,H,done))
    conclusion=get(law(lg.total,v,pv),j,source)
    finish(intros(lg.log_axioms(),gen(n,conclusion)))


if __name__=='__main__':
    packed.install()
    pad()
