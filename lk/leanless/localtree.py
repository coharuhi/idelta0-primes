"""Derive the interval laws directly from the sampler's local conditions.
The price of an arbitrary interval join is now proved. The pointwise
equalities and links are hypotheses on all eligible terminal states.
"""
from common import *
from leanless import interval as I, stripes as T, sampler as S, matrix as L
from leanless.detect import Isolation
from leanless.clock import law
from leanless.tiny import vs,every
from proof.library.large_normal import setup_normal
import polynomial as P
import sys


def premise_list(th,length):
    gs=[]
    for _ in range(length):
        f,th=W.expr[th][1:]
        gs.append(-f)
    return gs,th


def supply(flat,canonical=False):
    J,N,states,A,E,i,p=vs(2200,7)
    X,k,b=vs(2220,3)
    params=[J,N,states,E,A,X,b,k,*vs(2240,4),V(2284)]
    ready=at(flat,*params)
    hs,final=premise_list(ready.f,11)
    assert W.expr[final][0]=='E'
    done=apply(ready,*map(hyp,hs))
    # One row family for all intervals, using main and companion translates.
    q=V(2299)
    n,c=vs(1910,2)
    key=add(mul(J,states),q)
    def row(x):return suc(twice(twice(add(mul(key,N),x))))
    def label(l,a,pair=False):
        code=twice(add(mul(l,suc(n)),a))
        return suc(code) if pair else code
    def order(x,y):return R(twice(add(mul(add(mul(J,N),x),N),y)),Z)
    def query(t):return R(t,suc(add(M,A)))
    I.address=lambda l,a,pair=False:row(label(l,a,pair))
    tree=at(I.interval_tree(query),n,c)
    assert (I.n,I.c)==(n,c)
    (units,joint,never,always),result=premise_list(tree.f,4)
    l,a,u,v,w,p0,q0,y=vs(1930,8)
    pos=LT(Z,a)
    enough=LE(add(l,twice(a)),n)
    main=label(l,twice(a))
    alt=label(l,twice(a),True)
    children=[label(l,a),label(add(l,a),a)]
    align=I.aligned(list(map(row,[main,alt,*children])))
    link=conj(LT(main,N),LT(alt,N),order(main,alt),order(alt,main))
    point=All([l,a],chain(pos,enough,AND(align,link)))
    valid=R(suc(twice(key)),Z)
    condition=Ball(q,states,IF(valid,conj(units,point,never,always)))
    charged=hyp(LT(mul(c,mul(J,E)),M))
    goal=Bex(q,states,AND(valid,result))
    if canonical:
        from leanless.canonical import least_state,transport
        done=least_state(done,q,states)
    def found(lq,body):
        data=proj(body,0) if canonical else body
        ok,control=split(data)
        assert ok.f==valid
        e0,el,e2,e3=split(law(hyp(condition),q,lq,ok),4)
        aligned,linked=split(law(el,l,a,hyp(pos),hyp(enough)))
        bound0,bound1,order0,order1=split(linked,4)
        lp,ly=hyp(LT(p0,B)),hyp(LT(y,B))
        gp,gy=hyp(I.read(row(main),p0)),hyp(I.read(row(alt),y))
        before=law(control,main,bound0,alt,bound1,order0,p0,lp,y,ly,gp,gy)
        after=law(control,alt,bound1,main,bound0,order1,y,ly,p0,lp,gy,gp)
        def price(h):
            b0,u=D.data(h)
            v=W.expr[b0][1]
            val=right(pa(14,c,v,mul(J,E)),P.scale(c,h))
            return le_lt(val,D.add_l(mul(c,v),charged))
        close=pair(price(before),price(after))
        flat0=intro_all([(p0,B),(y,B)],intros([gp.f,gy.f],close))
        bill=gens([l,a],intros([pos,enough],pair(aligned,flat0)))
        assert bill.f==joint
        built=apply(tree,e0,bill,e2,e3)
        if canonical:return transport(built,q,lq,body,states)
        return give(goal,q,lq,pair(ok,built))
    result=get(done,q,found)
    return gens([*params,n,c],intros([*hs,LT(Z,M),charged.f,condition],result))


def main(depth,canonical=False,finish=None,name=None,index=I.untagged):
    global Z,O,M,B
    name=name or ('anchor_tree' if finish else ('canonical' if canonical else 'localtree'))
    I.start(depth,'certs/narrow/'+name+'.lk',index)
    I.norm,I.adj,I.derive=setup_normal()
    Z,O,M,B=W.Z,W.O,I.M,I.B
    for module in (T,S,L):
        module.Z,module.O,module.M,module.B=Z,O,M,B
        module.derive=I.derive
    T.matches=S.matches=I.sums_equal()
    T.blank=I.fixed(False)
    L.transfer=T.transfer(True)
    matrix=L.bound()
    t,l,flat=S.flatten(lambda a,n,c:Isolation(matrix,a,n,c))
    output=supply(flat,canonical)
    together=pack(I.counts,T.matches,T.blank,L.transfer,matrix,flat,output)
    combined=gens([I.h,B,I.U,I.b,M],intros(I.base,together))
    from leanless.padded import enlarge
    from leanless.scale import squares
    xs=vs(1970,4)
    conditions,frame,inputs=enlarge(*xs,depth)
    size=LE(M,squares(frame[0],depth))
    proof=law(combined,*frame,M,*inputs,hyp(size))
    graph=gens([*xs,M],intros([*conditions,size],proof))
    W.finish((finish or pack)(t,l,graph))
    print('local tree',W.total_lines,len(W.expr),flush=True)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
