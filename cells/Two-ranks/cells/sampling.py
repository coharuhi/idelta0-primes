"""From the one-bit averages to the final change of masked scores.
Four record types. All inequalities are on integer numerators.
"""
from local import *
import local as L
import pins
from pins import record
def given(formulas):return [hyp(f) for f in formulas]


def relation(kind,i,vs0):
    return record(i,kind,vs0)


def read(th,i,xs,ls,seen):
    return use(many(at(th,i),*zip(xs,ls)),seen)


def propagate(kind,active,witnesses,law,zero,pred,base,advance):
    def row(j,body):
        return every(params(active),IF(relation(kind,j,active),body))
    def goal(i):
        return row(i,pred(i,*active))
    def finish(i,result):
        return intro_all(params(active),intro(relation(kind,i,active),result))
    def assume(th,i):
        return use(many(th,*[(x,hyp(LT(x,B))) for x in active]),hyp(relation(kind,i,active)))
    initial=hyp(row(Z,zero))
    first=finish(Z,base(assume(initial,Z)))
    next0=some(params(witnesses),law(*witnesses))
    prior=hyp(A(j,row(suc(j),next0)))
    def get0(i,xs,ls,seen):
        assert i==j
        return use(many(hyp(goal(j)),*zip(xs,ls)),seen)
    second=wrap_ex(assume(at(prior,j),suc(j)),witnesses,
                   lambda *ps:advance(get0,ps[:-1],ps[-1]))
    proof=induction(j,goal(j),first,finish(suc(j),second))
    return [initial.f,prior.f],proof


def shifts():
    # R(4j, (x,y)) means two counts of the same menu test on seed shifts
    # differing on the first j bits only. At the next bit the two children
    # on the right can be ordered so that their new bits match the left.
    x,y,a,b,c,d=vs(460,6)
    def value(j0,x,y):return add(y,twice(prod(j0,D0)))
    def test(j0,x,y):return LE(x,value(j0,x,y))
    def law(a,b,c,d):
        return conj(record(j,0,[a,c]),record(j,0,[b,d]),
             LE(twice(x),sum0(a,b,twice(D0))),LE(add(c,d),sum0(y,y,twice(D0))))
    def base(p):return L.adj(p,x,value(Z,x,y))
    def step(prev,ls,data):
        r,s,u,v=split(data,4)
        l0=prev(j,[a,c],[ls[0],ls[2]],r)
        l1=prev(j,[b,d],[ls[1],ls[3]],s)
        two=twice(O)
        goal=L.derive(mul(two,x),mul(two,value(suc(j),x,y)),u,v,l0,l1)
        return cancel_times(twice_pos(pa(6)),goal)
    return propagate(0,[x,y],[a,b,c,d],law,LE(x,y),test,base,step)


def freed(shift):
    # For unshifted counts c,d sum the two shifted counts over the
    # possible masks on a single row of the large design.
    c,d,u,v,a,b,x,y=vs(470,8)
    def sides(i,c,d,u,v):
        return (add(mul(i,c),v),sum0(mul(i,d),u,twice(twice(prod(i,T0,D0)))))
    def test(i,c,d,u,v):return LE(*sides(i,c,d,u,v))
    def law(a,b,x,y):
        return conj(record(j,1,[c,d,a,b]),record(T0,0,[c,x]),record(T0,0,[y,d]),
                    EQ(add(a,x),u),EQ(add(b,y),v))
    def base(p):
        eu,ev=split(p)
        return L.derive(*sides(Z,c,d,u,v),same_le(eu),same_le(flip(ev)))
    def step(prev,ls,data):
        old,left0,right0,eu,ev=split(data,5)
        lc,ld=given([LT(c,B),LT(d,B)])
        used=prev(j,[c,d,a,b],[lc,ld,*ls[:2]],old)
        lower=read(shift,T0,[c,x],[lc,ls[2]],left0)
        higher=read(shift,T0,[y,d],[ls[3],ld],right0)
        return L.derive(*sides(suc(j),c,d,u,v),used,lower,higher,same_le(eu),same_le(flip(ev)))
    return propagate(1,[c,d,u,v],[a,b,x,y],law,AND(EQ(Z,u),EQ(Z,v)),test,base,step)


def row_scores():
    # Transpose the two finite sums. The two orientations of the choice
    # on the free row give a bound 2D for each sample seed.
    def law(now,old,bump):
        u,v=now
        a,b=old
        x,y=bump
        return [LE(x,add(y,twice(D0))),EQ(add(a,x),u),EQ(add(b,y),v)]
    def test(i,a,b):return LE(a,add(b,twice(prod(i,D0))))
    def base():return L.ident_le(Z,add(Z,twice(prod(Z,D0))))
    def step(prev,old,bump,now,facts):
        lx,ex0,ey=facts
        return L.derive(now[0],add(now[1],twice(prod(suc(j),D0))),
                  prev,lx,same_le(flip(ex0)),same_le(ey))
    return fold(2,2,2,law,test,base,step)


def masks(free,rows,pos):
    # Accumulate one comparison per mask. A single mask needs both
    # terminal records, on exactly the same two totals after transposition.
    u,v,a,b,c,d,x,y=vs(480,8)
    def limit(i):return prod(i,add(twice(twice(T0)),twice(O)),D0)
    def test(i,u,v):return LE(u,add(v,limit(i)))
    def law(a,b,c,d,x,y):
        return conj(record(j,3,[a,b]),record(P0,1,[c,d,x,y]),record(P0,2,[x,y]),
                    EQ(add(a,c),u),EQ(add(b,d),v))
    def base(p):
        eu,ev=split(p)
        return L.derive(u,add(v,limit(Z)),same_le(flip(eu)),same_le(ev))
    def step(prev,ls,data):
        before,left0,right0,eu,ev=split(data,5)
        prev0=prev(j,[a,b],ls[:2],before)
        high=read(free,P0,[c,d,x,y],ls[2:],left0)
        low=read(rows,P0,[x,y],ls[4:],right0)
        one=cancel_times(pos,L.derive(mul(P0,c),mul(P0,add(d,limit(O))),high,low))
        return L.derive(u,add(v,limit(suc(j))),prev0,one,same_le(flip(eu)),same_le(ev))
    return propagate(3,[u,v],[a,b,c,d,x,y],law,AND(EQ(Z,u),EQ(Z,v)),test,base,step)


def final_sampling(path):
    global j,Z,O,B,P0,T0,D0
    setup_local(path)
    L.record=record
    pins.B=L.B
    j,Z,O,B=L.j,W.Z,W.O,L.B
    P0,T0,D0,K,C,U,V=vs(450,7)
    pos=hyp(LT(Z,P0))
    budget=hyp(LE(prod(K,P0,add(twice(twice(T0)),twice(O)),D0),C))
    h0,shift=shifts()
    h1,free=freed(shift)
    h2,rows=row_scores()
    h3,moved=masks(free,rows,pos)
    lu,lv,present=given([LT(U,B),LT(V,B),record(P0,3,[U,V])])
    bound=read(moved,P0,[U,V],[lu,lv],present)
    claim=L.derive(mul(K,U),add(mul(K,V),C),P.scale(K,bound),budget)
    hs=[pos.f,budget.f,*h0,*h1,*h2,*h3,lu.f,lv.f,present.f]
    result=gens([P0,T0,D0,B,K,C,U,V],intros(hs,claim))
    finish(result)
    print("raw sampler",W.proofs)


if __name__=='__main__':final_sampling(sys.argv[1])
