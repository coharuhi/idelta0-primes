"""One simultaneous thinning operation with the numerical guards discharged."""
from common import *
from leanless.tiny import vs
from leanless.clock import law
from leanless.scale import doublings,squares
from concrete import logarithm
import reuse
import inst as specialize
import sys


def main(walk=False):
    setup('certs/narrow/walk_factor.lk' if walk else 'certs/narrow/factor.lk')
    W.subst_lemma=cache(W.subst_lemma)
    total,laws,selection=split(reuse.copy('narrow/walk_sampling' if walk else 'narrow/sampling'),3)
    print('sampling',W.total_lines,flush=True)
    log=logarithm()
    raw=specialize.copy('narrow/scale_logs',log)
    print('logarithms',W.total_lines,flush=True)
    verified=apply(raw,total,laws)
    X,H,u,T,w,Vmax=vs(1530,6)
    R0=doublings(W.O,64)
    size=LE(squares(R0,3),H)
    hs=[LT(W.Z,X),log(X,H),size]
    px,lx,large=map(hyp,hs)
    cap=squares(H,46)
    small=[LT(W.Z,i) for i in [T,w,Vmax]]+[LE(i,cap) for i in [T,w,Vmax]]
    given=law(verified,X,H,px,lx,large)
    def root(lu,p):
        floors,bounds=split(p)
        pt,pw,pv,*rest=map(hyp,small)
        room=law(bounds,T,w,Vmax,pt,pw,pv,*rest)
        alpha,beta,gamma=vs(1550,3)
        def fit(la,lb,lc,g):
            ra,rb,rc,sq,e0,e1,e2=split(g,7)
            return law(selection,X,u,u,T,w,Vmax,H,alpha,beta,gamma,px,pt,pw,pv,lx,ra,rb,rc,sq,e0,e1,e2)
        result=wrap_ex(room,[alpha,beta,gamma],fit)
        out=pair(floors,gens([T,w,Vmax],intros(small,result)))
        return give(Bex(u,H,out.f),u,lu,out)
    final=gens([X,H],intros(hs,get(given,u,root)))
    W.finish(pack(total,laws,final))


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main('walk' in sys.argv)
