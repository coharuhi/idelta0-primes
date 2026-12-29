"""Nine compositions turn the product estimate into padding of the
bit length by a factor 2^512. This proof temporarily uses R for log.
Its two hypotheses are proved for the arithmetic definition when the
padded count is assembled.
"""
from leanless.orbit.logspace import *
from leanless.scale import increase


def pad():
    start('jump')
    W.out.name=path('jump')
    import lengths as lg
    lg.setup_lengths()
    O,Z=W.O,W.Z
    X,H,y,z,n,j=vs(1940,6)
    px,lx=given([LT(Z,X),R(X,H)])
    def item(Y,py,v,lv,ly,amount):
        body=pack(py,ly,amount)
        return give(Bex(v,Y,body.f),v,lv,body)
    Y=mul(X,X)
    py=product(px,px)
    def first(ly,g):
        value=proj(g,0)
        low,_=lg.product_bounds(px,px,lx,lx,value)
        return item(Y,py,y,ly,value,low)
    init=get(law(lg.total,Y,py),y,first)
    step=close([X,H],[px,lx],init)
    w=V(1946)
    for i in range(9):
        def extend(ly,data):
            py,fy,low=split(data,3)
            def follow(lz,tail):
                pz,fz,lo=split(tail,3)
                amt=le_le(increase(low,1<<i),lo)
                return item(squares(Y,1<<i),pz,z,lz,fz,amt)
            return get(law(step,Y,w,py,fy),z,follow)
        out=get(law(step,X,H,px,lx),w,extend)
        step=close([X,H],[px,lx],out)
        Y=squares(Y,1<<i)
    # Pad the positive number n+1. Its binary length is j+1.
    v=suc(n)
    pv=at(D.zgt,n)
    Q=twice(v)
    height=squares(Q,512)
    def source(lj,entry):
        lv=proj(entry,0)
        lq=proj(law(lg.step,v,j,lv),0)
        def done(lh,final):
            pos,logh,bound=split(final,3)
            onej=left(eq0(O),D.add_r(pa(5,j),O))
            enough=le_le(right(eq0(doublings(O,512)),padding_size(Z)),increase(onej,512))
            low=pa(15,suc(j))
            tmp=suc(j)
            for _ in range(512):
                low=le_le(low,D.in_sum(tmp,tmp))
                tmp=twice(tmp)
            data=pack(lv,pos,logh,le_le(enough,bound),le_le(low,bound))
            return give(Bex(H,height,data.f),H,lh,data)
        result=get(law(step,Q,suc(j),twice_pos(pv),lq),H,done)
        return give(Bex(j,v,result.f),j,lj,result)
    conclusion=get(law(lg.total,v,pv),j,source)
    finish(intros(lg.log_axioms(),gen(n,conclusion)))


if __name__=='__main__':
    packed.install()
    pad()
