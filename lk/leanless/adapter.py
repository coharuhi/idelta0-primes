"""Insert the shared leaf certificate into the actual WPHP proof.

Construct primitive identities and transports for every replaced graph,
and project the closure at the predicate arguments requested by the proof.
"""
from leanless.leaf import Selector,stats
from leanless import tower as tw
from repeated import graph as G
from common import *
from pathlib import Path
import pickle
import sys
import subprocess
import itertools
from proof.library.wide_schema import rule


def equations(source,ids):
    with open(source,'rb') as f:
        for line in f:
            if line[:3]==b'eq ':
                args=tuple(map(int,line.split()[1:]))
                if abs(args[-1]) in ids:yield args


def main():
    directory=Path('certs/large')
    origin=directory/'leaves.lk'
    with (directory/'catalog.pkl').open('rb') as f:cat=pickle.load(f)
    with (directory/'eqs.pkl').open('rb') as f:eqs=pickle.load(f)
    selected=Selector(cat,len(cat['programs']))
    syntax,keeps,core,conclusion,offset=map(int,subprocess.check_output([directory/'index',origin]).split())
    print('index',syntax,keeps,core,conclusion,offset,flush=True)
    (directory/'prefix.bytes').write_text(str(offset)+'\n')
    orig=W.run
    def append(path):
        orig(path,syntax)
        print('keep',conclusion,10,file=W.out)
        W.proofs=2
    W.run=append
    tw.init(str(directory/'adapter.lk'),selected.weight)
    # The retained proof line 10 is identity for F_{2048*keeps+1}.
    # The writer does not open that subformula. All references are literal.
    W.expr[core]=('retained',)
    W.masks[core]=W.masks[abs(tw.up(tw.small))]
    W.identities[core]=2
    top=-core
    for _ in range((1<<17)-2048*keeps-1):
        top=tw.up(top)
        identity(top)
    stats('core')
    e=V(3820)
    fac=G.powers(tw.h,17)[-1]
    sel=selected
    slots=list(map(sel.var,sel.inside))
    def translate(values,t,v):
        h,B,U,b,N,_,i,r,f=values
        n,vals=cat['entries'][i,r,f]
        frame=list(map(sel.source,(h,B,U,b)))
        args=[sel.num(n),*map(sel.source,vals)]+[W.Z]*(sel.slots-len(vals))
        raw=G.clip(e,sel.source(N),t,v,tw.graph(top,fac,W.Z,e,v))
        for inner,outer in reversed(list(zip([tw.h,tw.B,tw.U,tw.b,*slots],frame+args))):
            raw=tw.let(inner,outer,raw)
        return raw
    def component(values):
        def mk(op,*xs):
            if op=='G':return translate(values,xs[5],xs[6])
            return W.syntax(op,*xs)
        f=rule(mk,sub,*map(sel.source,values),17)
        mask=W.masks[abs(f)]
        names=[sel.var(i) for i in sorted(cat['used']) if mask>>i&1]
        return All(names,f),names
    items=[component(vals) for _,vals in cat['calls']]
    bundle=conj(*(x[0] for x in items))
    pieces=split(fact(bundle,1),len(items))
    links=[]
    for p0,(_,names),(source,_) in zip(pieces,items,cat['calls']):
        proof=at(p0,*names)
        links.append(('call',source,proof.n))
    stats('calls')
    graph={}
    for source,args in cat['graphs']:
        h,B,U,b,N,t,v,i,r,f=args
        dest=translate([h,B,U,b,N,0,i,r,f],sel.source(t),sel.source(v))
        graph[source]=dest
        links.append(('graph',source,dest,identity(dest)))
        if len(graph)%1000==0:stats('graphs',len(graph))
    stats('graphs done')
    for x,s,t,q in eqs:
        var,old,new=map(sel.source,(x,s,t))
        f=graph[abs(q)]*(1 if q>0 else -1)
        p=W.subst_lemma(var,f,old,new)
        u,v=sub(f,var,old),EQ(old,new)
        n=W.weak(p,{u,v}).n
        links.append(('eq',x,s,t,q,n))
    # Preserve the selected theorem and identity sequents across all body keeps.
    tables={}
    with (directory/'links.txt').open('w') as f:
        for *args,index in links:
            print(*args,tables.setdefault(index,len(tables)+1),file=f)
    print('keep',*tables,file=W.out)
    W.out.close()
    with (directory/'adapter.txt').open('w') as f:
        print(len(W.expr)-1,len(tables),file=f)
    stats('emitted')


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if len(sys.argv)>1 and sys.argv[1]=='eqs':
        d=Path('certs/large')
        with (d/'catalog.pkl').open('rb') as f:data=pickle.load(f)
        ids={x for x,_ in data['graphs']}
        with (d/'eqs.pkl').open('wb') as f:
            pickle.dump(list(equations('certs/wphp.lk',ids)),f)
    else:main()
