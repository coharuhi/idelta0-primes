"""An edited row beats every family of column-indexed approximations
with locally certified bounds on the error at each slot. All marks are
literal failures of reading the specified edit or a required earlier entry.
"""
from pathlib import Path
from common import *
from leanless.tiny import some,every,many,ors,vs
from leanless.orbit import pivot as P
import inst as include
import sys


def pairid(a,b):return add(P.sq(add(a,b)),a)


def key():
    c,k,u,a=vs(1600,4)
    return pairid(pairid(c,k),pairid(u,a))


def offer(t,z):return R(suc(twice(pairid(key(),twice(t)))),z)
def data(x,y):return R(suc(twice(pairid(key(),suc(twice(x))))),y)
def graph(x,y):return R(twice(x),y)
def read(z,k,w):return graph(add(mul(k,M),z),w)
def label(k,i):return graph(k,add(M,i))


def dy(r):
    a,b,h=vs(240,3)
    even=Bex(h,suc(a),EQ(twice(h),a))
    return AND(LT(P.Z,r),every([(a,suc(r)),(b,suc(r))],chain(EQ(mul(a,b),r),LT(P.O,a),even)))


def injury(i,z):
    return AND(label(k,i),-read(z,k,u))


def past(i,z):
    bad=Bex(w,M,AND(read(c,j,w),-read(z,j,w)))
    return Bex(j,k,conj(dy(j),label(j,i),bad))


def marked(i,t):
    return Bex(b,M,AND(offer(t,b),OR(injury(i,b),past(i,b))))


def setup_edit():
    global M,H0,c,k,u,a,b,j,w,t,y,i,chart,asked
    M,H0=vs(1590,2)
    c,k,u,a,b,j,w,t,y,i=vs(1600,10)
    chart=hyp(Ball(j,suc(H0),IF(dy(j),Bex(i,P.L,label(j,i)))))
    asked=Ball(t,P.p,Bex(b,M,offer(t,b)))


def fix_point(within,clear,ready,lk,dk):
    # The variables t and b are the point returned by the grid proof
    # and a code given at that point. All failures would mark this point.
    def written(lb,ok):
        def clean(i,li,reject0):
            z=give(marked(i,t),b,lb,pair(ok,reject0))
            return z,inst(clear,i,li)
        def new(li,tag):
            lost=-read(b,k,u)
            miss=ors(pair(tag,hyp(lost)),past(i,b))
            return prove_by_contra(lost,*clean(i,li,miss))
        now=get(use(inst(chart,k,lk),dk),i,new)
        lj,dj,lw,original=map(hyp,[LT(j,k),dy(j),LT(w,M),read(c,j,w)])
        def old(li,tag):
            lost=-read(b,j,w)
            bad=give(Bex(w,M,AND(read(c,j,w),lost)),w,lw,pair(original,hyp(lost)))
            fault=give(past(i,b),j,lj,pack(dj,tag,bad))
            return prove_by_contra(lost,*clean(i,li,ors(fault,injury(i,b),False)))
        keep=get(use(inst(chart,j,lt_trans(lj,lk)),dj),i,old)
        keep=gen(j,intros([lj.f,dj.f],gen(w,intros([lw.f,original.f],keep))))
        return lb,pair(now,keep)
    def candidate(lb,ok):
        bound,works=written(lb,ok)
        return give(replacement,b,bound,works)
    return get(inst(ready,t,within),b,candidate)


def build(path,adapt=None):
    global replacement
    P.R=data if adapt is None else lambda x,y:data(twice(x),y)
    P.marked=marked
    point=P.core(path,setup_edit)
    print('full point bound',W.total_lines,flush=True)
    valid=P.rules[2:]
    if adapt is not None:point,valid=adapt(path,point,valid)
    evidence=conj(asked,*valid)
    ready,*other=split(hyp(evidence),1+len(valid))
    for fact0 in other:point=cut(fact0,point)
    assert point.ctx=={P.small.f,P.scale.f,evidence}
    swap={407:1605,408:1606,1605:407,1606:408}
    row=at(include.copy('orderedrow',graph,lambda x:swap.get(x,x),directory=Path(path).parent),M,H0)
    assumptions=[]
    for _ in range(8):
        f=-W.expr[row.f][1]
        assumptions.append(f)
        row=use(row,hyp(f))
    impossible=A(a,-evidence)
    answer=some([(c,M),(k,suc(H0))],AND(dy(k),Bex(u,M,impossible)))
    def slot(lc,lk,info):
        dk,failure=split(info)
        def edit(lu,no):
            global replacement
            replacement=-no.f
            chosen=get(point,t,lambda lt,clear:fix_point(lt,clear,ready,lk,dk))
            veto=gen(a,prove_by_contra(evidence,chosen,no))
            middle=give(Bex(u,M,impossible),u,lu,veto)
            slots=give(Bex(k,suc(H0),AND(dy(k),Bex(u,M,impossible))),k,lk,pair(dk,middle))
            return give(answer,c,lc,slots)
        return get(failure,u,edit)
    result=wrap_ex(row,[c,k],slot)
    all_vars=[M,H0,P.B,P.L,P.p,P.s,P.d,P.Q]
    premises=assumptions+[chart.f,P.small.f,P.scale.f]
    W.finish(gens(all_vars,intros(premises,result)))
    print('editing',W.total_lines,flush=True)


if __name__=='__main__':build(sys.argv[1])
