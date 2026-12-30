"""Leave passive hypotheses on the proof side of a lemma cut.

A proof of D,Gamma can supply D,forall x(join Gamma). Each use needs only
Gamma and the dual lemma. On the way up to the cut no rule can require a
member of D, and no variable of D can be generalized at the proof site.
The call sites may cross eigenvariable rules, so close the joint formula
over exactly the affected free variables. See collision/README.md.

This is an untrusted proof writer. The set checker validates the result.
"""
from pathlib import Path
import gc
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Two-ranks'/'tools'))
import tree


def scopes(P,root,cuts):
    sites={i:[] for i in cuts}
    ends={}
    for u in tree.postorder(root):
        if u.kind=='call':sites[u.idx].append(u)
        if u.kind=='cut':ends[u.idx]=u
    plans={}
    count=0
    size=0
    saved=0
    # If a use crosses another lemma's introduction, that lemma depends
    # on this one, so its original line number is greater.
    for i in sorted(sites,reverse=True):
        starts=sites[i]
        end=ends[i]
        passive=set(P.seq[i])
        eigen=0
        # Trace each use up to the point where its lemma is cut in.
        for n in starts:
            while n.parent is not end:
                p=n.parent
                if p.kind=='close':
                    # A different lemma is generalized on this path.
                    inherited,generalized=plans[p.idx]
                    passive.difference_update(inherited)
                    eigen|=generalized
                elif p.kind=='raw':
                    op,args=P.raw[p.idx]
                    if op=='all':eigen|=P.free[args[2]]
                    if passive:
                        if op=='or':passive.difference_update(args)
                        elif op=='cut':passive.discard(args[0] if n is p.children[0] else -args[0])
                        elif op=='and':passive.discard(args[0] if n is p.children[0] else args[1])
                        else:
                            assert op in ('all','ex')
                            # The quantified formula has higher rank than
                            # the instance, so the instance disappears.
                            passive.intersection_update(P.seq[p.idx])
                else:assert p.kind=='cut'
                n=p
        mask=P.fv[i]&eigen
        drop={f for f in passive if not P.free[abs(f)]&mask}
        gamma=[f for f in P.seq[i] if f not in drop]
        if not gamma:
            drop.clear()
            gamma=P.seq[i]
        plans[i]=(gamma,mask)
        count+=len(drop)*len(starts)
        size+=sum(P.value(f) for f in drop)*len(starts)
        saved+=(P.nv[i]-mask.bit_count())*(1+len(starts))
    print(count,'passive formulas omitted,',size,'symbols,',saved,'fewer quantifier steps',flush=True)
    return plans


if __name__=='__main__':
    gc.disable()
    trace,proof,target,ratio,minimum=sys.argv[1:]
    P=tree.Proof(trace,proof)
    cuts=P.select(float(ratio),float(minimum))
    root=tree.unshare(P,cuts)
    tree.emit(P,root,cuts,target,scopes(P,root,cuts))
