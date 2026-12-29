"""Conditional primitive derivation with the actual induction formula.
Run with PYTHONPATH pointing at the upstream lk directory.
"""
import sweep as M
import sys
import argparse
from pathlib import Path
from common import *
import polynomial as P
from arithmetic import next_gt

sys.setrecursionlimit(50000)


class Import:
    def __init__(self):
        self.maps={}
    def __call__(self,f):
        if f in self.maps:return self.maps[f]
        for i in M.reachable([f]):
            if i in self.maps:continue
            op,*args=M.nodes[i]
            if op=='v':
                # Rename n so the conclusion literally matches certs/wphp.goal.
                if args[0]==1:args=[141]
            else:args=[self.maps[k] for k in args]
            y=W.syntax(op,*args)
            self.maps[i]=y
            self.maps[-i]=-y
        return self.maps[f]


def main(args):
    M.init(args.weights)
    t=Import()
    args.out.mkdir(exist_ok=True,parents=True)
    setup((args.out/'padded.lk').as_posix())
    P.init()
    Z,O=W.Z,W.O
    n,x,z,y=[V(i) for i in range(141,145)]
    pos=LT(Z,n)
    total=Ball(x,twice(n),Bex(y,n,R(x,y)))
    hit=Bex(x,twice(n),Bex(z,twice(n),Bex(y,n,
            AND(R(x,y),AND(R(z,y),-EQ(x,z))))))
    unit_pos,small,margin,gap0,start,flip_step,merge_step,end=map(t,M.given())
    h=[unit_pos,small,margin,gap0,IF(total,IF(-hit,start)),flip_step,
       IF(-hit,merge_step),end]
    j,i,k,u,b,l,g,v3,lim,z0,z1=[t(v) for v in [M.V(100),M.V(101),M.K,M.unit,
        M.cost,M.span,M.gap0,M.three,M.radix,M.V(106),M.V(107)]]
    value=t(M.value(M.V(100),M.V(101)))
    assert M.bounded[abs(M.value(M.V(100),M.V(101)))]
    def val(r,s):return W.sub(W.sub(value,j,r),i,s)
    def pay(r,s):return add(mul(mul(v3,r),u),mul(s,b))
    def weighted(z):return mul(k,z)
    mass=weighted(u)
    initial=P.adjust(D.in_sum(mass,pay(Z,Z)),mass,add(mass,pay(Z,Z)))
    base=give(val(Z,Z),u,hyp(small),pair(apply(hyp(h[4]),hyp(total),hyp(-hit)),initial))
    J=t(M.J)
    stage=hyp(LE(j,J))
    tick=hyp(LE(suc(i),l))
    def advance(source,rule,wit,r,s,incr):
        # The two kinds of step have the same continuation: exhibit the next
        # exact count, transfer the lower bound and charge an increment.
        def first(bound,data):
            present,old=split(data)
            chosen=apply(rule,bound,present)
            def second(ub,info):
                table,small_loss=split(info)
                now=le_le(old,plus_bounds(small_loss,incr))
                now=P.adjust(now,mass,add(weighted(wit),pay(r,s)))
                return give(val(r,s),wit,ub,pair(table,now))
            return get(chosen,wit,second)
        return get(source,z0,first)

    f=IF(LE(i,l),val(j,i))
    before=lt_le(next_gt(i),tick)
    rule=apply(at(hyp(flip_step),j,i,z0),stage,before)
    progressed=advance(use(hyp(f),weak_lt(before)),rule,z1,j,suc(i),pa(15,pay(j,i)))
    ip=induction(i,f,intro(LE(Z,l),hyp(val(j,Z))),intro(tick.f,progressed))
    sweep=gen(j,intros([stage.f,val(j,Z)],apply(at(ip,l),pa(15,l))))
    def run(r,ok,p0):return apply(at(sweep,r),ok,p0)
    # Across a merge use 2 units for collisions, plus the sweep's single unit.
    f=IF(LE(j,J),val(j,Z))
    tick=hyp(LE(suc(j),J))
    before=lt_le(next_gt(j),tick)
    p0=run(j,weak_lt(before),use(hyp(f),weak_lt(before)))
    rule=apply(at(use(hyp(h[6]),hyp(-hit)),j,z0),before)
    incr=D.plus_l(mul(mul(v3,j),u),hyp(margin))
    progressed=advance(p0,rule,z1,suc(j),Z,incr)
    ip=induction(j,f,intro(LE(Z,J),base),intro(tick.f,progressed))
    final=run(J,pa(15,J),apply(at(ip,J),pa(15,J)))
    def close(bound,data):
        held,old=split(data)
        upper=apply(at(hyp(end),z0),bound,held)
        small0=D.plus_l(mul(mul(v3,J),u),hyp(margin))
        strict=le_lt(P.adjust(small0,pay(J,l),mul(suc(mul(v3,J)),u)),
                      D.mul_lt(hyp(gap0),hyp(unit_pos)))
        return lt_le(le_lt(old,D.add_l(weighted(z0),strict)),upper)
    bad=get(final,z0,close)
    yes=prove_by_contra(-hit,bad,pa(15,D.data(bad)[0]))
    assert yes.f==hit and yes.ctx==frozenset(h+[total])
    # Package the eight hypotheses once. Existentially quantify parameters, then
    # discharge a single, universally quantified availability assumption.
    block=conj(*h)
    for fact0 in split(hyp(block),len(h)):yes=cut(fact0,yes)
    tail=block
    for u in reversed([V(i) for i in range(2,getattr(M,'last_parameter',33)+1)]):
        assert yes.ctx==frozenset([tail,total])
        lift0=E(u,tail)
        yes=Fact(yes.f,(yes.ctx-{tail})|{lift0},line('all',yes.n,u,-tail,u))
        tail=lift0
    availability=A(n,IF(pos,tail))
    ncase=cut(apply(at(hyp(availability),n),hyp(pos)),yes)
    conclusion=gen(n,intros([pos,total],ncase))
    out=intro(availability,conclusion)
    assert W.masks[abs(out.f)]==0
    finish(out)
    from emit_lk import write_goal
    write_goal(str(args.out/'target.lk'),conclusion.f)
    write_goal(str(args.out/'assumption.lk'),availability)
    print('assumption => target. Raw strict proof:',W.proofs)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('weights',type=Path)
    a.add_argument('out',type=Path)
    main(a.parse_args())
