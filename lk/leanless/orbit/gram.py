"""Row sum estimate for an arbitrary grid of prefix records.
Every calculation becomes ordinary LK over a single binary predicate.
"""
from functools import cache
from common import *
from leanless.tiny import some,every,many,vs
from proof.library.large_normal import setup_normal
import polynomial as P
from leanless.orbit import cauchy as CS
from leanless.orbit.cauchy import sq
import sys


def cells(xs):return [(x,B) for x in xs]


def code(i,j,F):
    # F contains A(i), A(j), the two charges, the positive and
    # negative parts of the inner product of the two prefix vectors.
    key=add(sq(add(i,j)),i)
    w=F[0]
    for v in F[1:]:w=add(mul(w,B),v)
    return R(suc(twice(key)),w)


def edge(i,j,F,G):
    return [code(i,j,F),code(suc(i),j,G)]


def zero(F):return conj(*(EQ(z,Z) for z in F[2:]))


def pos(F):return twice(F[4])
def neg(F):return add(add(F[2],F[3]),twice(F[5]))


def comp(F,G):return LE(add(pos(G),neg(F)),add(neg(G),pos(F)))


def bound(F):return LE(pos(F),neg(F))


def cost(F,r):
    return LE(F[r+2],mul(K,F[r]))


def perimeter(F,G,r):
    return LE(add(G[r+2],mul(K,F[r])),add(F[r+2],mul(K,G[r])))


def local(F,G,L,M,H,x,y):
    # F and G are the upper pair at j+1, L and M lie directly below.
    # The mixed difference is G+L-F-M.
    def high(t):return add(G[t],L[t])
    def low(t):return add(F[t],M[t])
    return conj(LE(add(low(2),mul(H,sq(x))),high(2)),
                LE(add(low(3),mul(H,sq(y))),high(3)),
                LE(add(high(4),low(5)),add(add(low(4),high(5)),mul(H,mul(x,y)))))


def run(j,vars,ps):
    return many(j,*zip(vars,ps))


def use_all(pr,xs):
    return run(pr,xs,[hyp(LT(x,B)) for x in xs])


def init():
    global side,below,hcost,vcost,square,assumptions
    side=hyp(A(j,every(cells(F),IF(code(Z,j,F),zero(F)))))
    below=hyp(A(i,every(cells(F),IF(code(i,Z,F),zero(F)))))
    def step(r):
        old=code(i,j,L)
        new=code(i,suc(j),F) if r else code(suc(i),j,F)
        prior=some(cells(L),AND(old,perimeter(L,F,r)))
        return hyp(All([i,j],every(cells(F),IF(new,prior))))
    hcost,vcost=step(0),step(1)
    quad=some(cells(L+M+[h,x,y]),conj(*edge(i,j,L,M),local(F,G,L,M,h,x,y)))
    square=hyp(All([i,j],every(cells(F+G),chain(*edge(i,suc(j),F,G),quad))))
    assumptions=[t.f for t in (side,below,hcost,vcost,square)]


def null(F0,statement):
    e=split(statement,4)
    q=pa(15,Z)
    def trivial(k):return left(flip(e[k]),q)
    def pay(k):return right(flip(e[k]),q)
    return tuple(map(trivial,range(4))),tuple(map(pay,range(4)))


def coordinate(r):
    # Along each axis the relevant charge is bounded by the budget.
    z,t=(j,i) if r else (i,j)
    def point(v):return code(t,v,F) if r else code(v,t,F)
    def I(v):return every(cells(F),IF(point(v),cost(F,r)))
    def close(v,q):return intro_all(cells(F),intro(point(v),q))
    base=use(use_all(at(below if r else side,t),F),hyp(point(Z)))
    q=le_le(null(F,base)[0][r],pa(5,mul(K,F[r])))
    start=close(Z,q)
    next0=use(use_all(at(vcost if r else hcost,i,j),F),hyp(point(suc(z))))
    def take(*args):
        *ls,info=args
        prev,amt=split(info)
        known=use(run(hyp(I(z)),L,ls),prev)
        return derive(F[r+2],mul(K,F[r]),known,amt)
    step=close(suc(z),wrap_ex(next0,L,take))
    return gen(t,induction(z,I(z),start,step))


def increasing():
    # Compare adjacent columns. A whole row of predecessors is never coded.
    def I(t):return every(cells(F+G),chain(*edge(i,t,F,G),comp(F,G)))
    def close(t,proof):return intro_all(cells(F+G),intros(edge(i,t,F,G),proof))
    def start(at_i,Fs):
        step=use(use_all(at(below,at_i),Fs),hyp(code(at_i,Z,Fs)))
        return null(Fs,step)
    fn,fp=start(i,F)
    gn,gp=start(suc(i),G)
    left0,right0=D.data(hyp(comp(F,G)))[::-1]
    q=derive(left0,right0,gn[2],gn[2],fn[0],fn[1],fn[3],fn[3],
             gp[0],gp[1],gp[3],gp[3],fp[2],fp[2])
    base=close(Z,q)
    data=apply(use_all(at(square,i,j),F+G),*map(hyp,edge(i,suc(j),F,G)))
    def take(*args):
        *ls,info=args
        ll,mm,entry=split(info,3)
        prior=apply(run(hyp(I(j)),L+M,ls),ll,mm)
        bh,bv,xy=split(entry,3)
        cross=P.scale(h,P.nonnegative(x,y))
        # Price the mixed increment by the arithmetic mean of the
        # two squared contributions.
        return derive(left0,right0,prior,bh,bv,xy,xy,cross)
    next0=wrap_ex(data,L+M+[h,x,y],take)
    return gen(i,induction(j,I(j),base,close(suc(j),next0)))


def grid(inc):
    def I(t):return every(cells(G),IF(code(t,j,G),bound(G)))
    def close(t,q):return intro_all(cells(G),intro(code(t,j,G),q))
    bottom=use(use_all(at(side,j),G),hyp(code(Z,j,G)))
    n,p=null(G,bottom)
    start=close(Z,derive(pos(G),neg(G),n[2],n[2],p[0],p[1],p[3],p[3]))
    source=use(use_all(at(hcost,i,j),G),hyp(code(suc(i),j,G)))
    # The bound variables of the predecessor witness are L. Instantiate
    # them using F, so that they can also enter the comparison.
    def take(*args):
        *ls,info=args
        prev=proj(info,0)
        first=use(run(hyp(I(i)),F,ls),prev)
        other=use_all(run(at(inc,i,j),F,ls),G)
        found=apply(other,prev,hyp(code(suc(i),j,G)))
        return derive(pos(G),neg(G),first,found)
    next0=wrap_ex(source,F,take)
    return gen(j,induction(i,I(i),start,close(suc(i),next0)))


def conclusion(total,first,second):
    # Diagonal bound at i: P-N <= K*A(i)
    i=V(1350)
    cell=hyp(code(i,i,F))
    cost0,cost1,tot=[use(use_all(at(t,i,i),F),cell) for t in (first,second,total)]
    eq=hyp(EQ(F[0],F[1]))
    cost1=right(lift(flip(eq),lambda z:mul(K,z)),cost1)
    u=add(F[5],mul(K,F[0]))
    p=derive(twice(F[4]),twice(u),cost0,cost1,tot)
    small=hyp(LT(u,F[4]))
    end=prove_by_contra(small.f,twice_lt(small),p)
    return gen(i,intro_all(cells(F),intros([cell.f,eq.f],end)))


def core(path,combine=False,configure=None):
    global Z,B,K,i,j,x,y,h,F,G,L,M,norm,adj,derive
    W.run(path)
    Z=D.Z=W.Z
    D.O=W.O
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    norm,adj,derive=setup_normal()
    B,K,i,j,x,y,h=vs(1300,7)
    F,G,L,M=[vs(n,6) for n in (1310,1320,1330,1340)]
    if configure is not None:configure()
    init()
    first,second=coordinate(0),coordinate(1)
    print('axes',W.total_lines,flush=True)
    inc=increasing()
    print('mixed differences',W.total_lines,flush=True)
    total=grid(inc)
    print('rectangle',W.total_lines,flush=True)
    bound0=conclusion(total,first,second)
    if combine:
        additional,cs=CS.core(B,True)
        a,b,c,d=CS.entries
        t,k=vs(1351,2)
        same=hyp(EQ(F[0],F[1]))
        match=hyp(EQ(add(F[5],a),F[4]))
        cell=hyp(code(t,t,F))
        entry=hyp(CS.record(k,a,b,c,d))
        cross=use(use_all(at(cs,k),CS.entries),entry)
        fee=apply(use_all(at(bound0,t),F),cell,same)
        w=mul(K,F[0])
        raw=left(flip(match),fee)
        cap=derive(a,w,raw)
        final=derive(add(sq(c),sq(d)),add(mul(b,w),twice(mul(c,d))),cross,P.scale(b,cap))
        conclusion0=gens([t,k],intro_all(cells(F+CS.entries),
                      intros([cell.f,entry.f,same.f,match.f],final)))
        return assumptions+additional,conclusion0
    else:
        return assumptions,bound0


def build(path):
    premises,conclusion0=core(path,len(sys.argv)>2)
    W.finish(gens([B,K],intros(premises,conclusion0)))


if __name__=='__main__':build(sys.argv[1])
