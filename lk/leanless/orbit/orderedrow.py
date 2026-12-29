"""An explicit address map in place of an arithmetic logarithm graph.
Its only assumptions are totality, functionality and strict order on the
dyadic arguments up to B. The decoder remains partial.
"""
from common import *
from leanless.tiny import some,every,many
from leanless.orbit import liftrow as A0
from leanless.orbit.liftrow import Q,S,names,chosen,coded,single
import sys


def place(x,y):return R(x,add(B,y))


def functional():
    c,k,u,v=names(1402,4)
    i,j=names(580,2)
    dk=hyp(S.dy(k))
    lu=hyp(LT(u,B))
    def first(li,d1):
        def second(lj,d2):
            eq=apply(many(use(inst(unique,k,hyp(LT(k,suc(B)))),dk),(i,li),(j,lj)),proj(d1,0),proj(d2,0))
            move=rw(eq,lambda t:chosen(L,c,t,u),proj(d1,1))
            return single(L,c,j,u,v,lu,move,proj(d2,1))
        return get(hyp(coded(c,k,v)),j,second)
    result=get(hyp(coded(c,k,u)),i,first)
    both=intros([coded(c,k,u),coded(c,k,v)],result)
    return intro_all([(c,B),(k,suc(B))],intro(dk.f,intro_all([(u,B),(v,B)],both)))


def build(path):
    global B,L,Z,O,unique
    A0.init(str(path))
    B,L,Z,O=A0.B,A0.L,A0.Z,A0.O
    A0.log=place
    tree=A0.realize()
    k,j,i,m=names(600,4)
    dy=S.dy(k)
    total=hyp(Ball(k,suc(B),IF(dy,Bex(m,L,place(k,m)))))
    unique=hyp(Ball(k,suc(B),IF(dy,every([(i,L),(m,L)],chain(place(k,i),place(k,m),EQ(i,m))))))
    order=hyp(Ball(k,suc(B),IF(dy,Ball(j,k,IF(S.dy(j),every([(i,L),(m,L)],
                                      chain(place(j,i),place(k,m),LT(i,m))))))))
    missed=use(A0.diagonal_instance(),functional())
    c,k,u,out,j,w=map(V,[1402,1403,1404,1406,1407,1408])
    m,i=names(590,2)
    def slot(lc,lk,info):
        dk,fail=split(info)
        def address(fit,km):
            def value_case(lu,forbid):
                def copied(lo,record):
                    def seen(x,lx,v,lv,condition):
                        return use(inst(inst(record,x,lx),v,lv),condition)
                    same=EQ(m,m)
                    trivial=intro(-same,absurd(refl(m),hyp(-same),chosen(L,c,m,u)))
                    current=seen(m,fit,u,lu,pair(intro(same,refl(u)),trivial))
                    written=give(coded(out,k,u),m,fit,pair(km,current))
                    lt,dj,lw=map(hyp,[LT(j,k),S.dy(j),LT(w,B)])
                    past=hyp(coded(c,j,w))
                    def saved(li,previous):
                        ji,hit=split(previous)
                        cmp=use(inst(use(inst(order,k,lk),dk),j,lt),dj)
                        earlier=apply(many(cmp,(i,li),(m,fit)),ji,km)
                        eq=EQ(i,m)
                        bad=D.L(hyp(eq),earlier)
                        first=intro(eq,absurd(bad,pa(15,m),EQ(w,u)))
                        kept=seen(i,li,w,lw,pair(first,intro(-eq,hit)))
                        return give(coded(out,j,w),i,li,pair(ji,kept))
                    saved_all=gen(j,intros([lt.f,dj.f],gen(w,intros([lw.f,past.f],get(past,i,saved)))))
                    witness=give(-forbid.f,out,lo,pair(written,saved_all))
                    return absurd(witness,forbid,Q.missed())
                return get(at(tree,c,m,u),out,copied)
            return get(fail,u,value_case)
        return get(use(inst(total,k,lk),dk),m,address)
    out0=wrap_ex(missed,[c,k],slot)
    proof=cut(Q.full(),out0)
    result=prove_by_contra(-Q.missed(),proof,hyp(-Q.missed()))
    assumptions=[Q.b0.f,A0.one.f,Q.dyL.f,S.dy(B),total.f,unique.f,order.f,A0.func.f]
    assert set(result.ctx)<=set(assumptions)
    W.finish(gens([B,L],intros(assumptions,result)))


if __name__=='__main__':build(sys.argv[1])
