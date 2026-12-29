"""Supply the canonical tree with all arithmetic parameters. Only local
table identities, initial state and transitions remain in its implication.
"""
from common import *
from leanless.tiny import vs,some
from leanless.clock import law
from leanless.localtree import premise_list
from leanless.scale import doublings as dbl,squares as sq
from concrete import logarithm
import inst as specialize
import sys


def finish(t,l,graph,callers=False,independent=False):
    parameters=apply(specialize.copy('narrow/anchor_parameters_logs',logarithm()),t,l)
    h,B,U,m,n,c=xs=vs(2440,6)
    X,L,j,v,P,p,word,A,E=variables=vs(2446,9)
    H=add(h,dbl(W.O,512))
    b=add(add(twice(suc(j)),suc(j)),suc(twice(v)))
    rate=mul(sq(H,9),sq(H,1))
    M=mul(sq(P,1),twice(sq(p,1)))
    N,S,cap=vs(2470,3)
    given,body=premise_list(at(parameters,*xs).f,7)
    hs=list(map(hyp,given))
    bounds=[]
    for a in variables:
        _,y,raw=W.expr[body]
        assert a==y
        index=-W.expr[-raw][1]
        bounds.append(W.expr[index][2])
        body=-W.expr[-raw][2]
    base=law(parameters,*xs,*hs)
    print('parameters supplied',W.total_lines,len(W.expr),flush=True)
    def got(*args):
        *limits,facts=args
        assert facts.f==body
        px,lx,lh,ln,dv,lim,vt,dp,lp,field0,fp,pw0,ident,da,ba,pay,upper,saved,desc,risk,credit,pm,size=split(facts,23)
        stage=law(graph,h,B,U,m,M,*hs[:4],weak_lt(size))
        frame=split(stage,7)[-1]
        ready=at(frame,j,N,S,E,A,X,b,H,P,word,b,rate,cap,n,c)
        exact=apply(ready,proj(da,0),px,ba,lx,weak_lt(saved),proj(dp,0),pw0,risk)
        values,_=premise_list(exact.f,6)
        start,links,transition=map(hyp,values[:3])
        actual=apply(exact,start,links,transition,pm,credit)
        if callers is True:
            from leanless.consumers import consumers
            actual=intro(values[5],consumers(use(actual,hyp(values[5])),n,c,M,A))
        if callable(callers):
            joint=callers(values,actual,n,c,M,A)
        else:
            joint=intros(values[:3],actual)
        claim=gens([N,S,cap],joint)
        if independent:return intro(body,claim)
        output=pair(facts,claim)
        goal=some(list(zip(variables,bounds)),output.f)
        return intro_exists(goal,list(zip(variables,limits)),output)
    if independent:final=pair(base,gens(variables,got(hyp(body))))
    else:final=wrap_ex(base,variables,got)
    return pack(t,l,gens(xs,intros(given,final)))


if __name__=='__main__':
    from leanless import localtree
    sys.setrecursionlimit(50000)
    if sys.argv[1:]==['callers']:
        localtree.main(13,True,lambda t,l,g:finish(t,l,g,True),'anchor_caller')
    else:
        localtree.main(13,True,finish)
