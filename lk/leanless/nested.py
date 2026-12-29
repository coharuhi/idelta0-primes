"""Generate an ordinary LK proof with two levels of short sums expanded.

The adapter from the preceding pass supplies one literal subformula identity.
No readback of source expressions or proof references is trusted by LK.
"""
from pathlib import Path
import pickle
from functools import cache
import subprocess
import sys
import time
from common import *
from leanless.leaf import Selector,stats
from leanless import tower as tw, fastsum as fs
from leanless.adapter import equations
from repeated import graph as G

d=Path('certs/large')
dest=Path('certs/deeper')


def read(name):
    with (d/name).open('rb') as f:return pickle.load(f)


def protect(sel,top,e,frame,depth):
    fac=G.powers(frame[0],depth)[-1]
    slots=list(map(sel.var,sel.inside))
    @cache
    def inner(n,h,B,U,b,N,t,v,*vals):
        assert len(vals)==sel.programs[n][3]
        args=[sel.num(n),*vals]+[W.Z]*(sel.slots-len(vals))
        raw=G.clip(e,N,t,v,top(fac,W.Z,e,v))
        for x,a in reversed(list(zip([*frame,*slots],[h,B,U,b,*args]))):
            raw=tw.let(x,a,raw)
        return raw
    return inner


def resume(path):
    syntax,extra=map(int,(d/'adapter.txt').read_text().split())
    meta=dest/'core.txt'
    if not meta.exists():
        meta.write_bytes(subprocess.check_output([d/'index',d/'leaves.lk']))
    _,keeps,core,_,_=map(int,meta.read_text().split())
    unmap=W.syntax
    data=read('catalog.pkl')
    sel=Selector(data,len(data['programs']))
    taken=W.syntax.taken|set(sel.inside)|{sel.x,sel.y}
    run=W.run
    def append(path):
        run(path,syntax)
        W.proofs=extra+1
    W.run=append
    subst=W.subst_lemma
    tw.init(str(path),sel.weight)
    W.subst_lemma=subst
    W.expr[core]=('retained',)
    W.masks[core]=W.masks[abs(tw.up(tw.small))]
    W.identities[core]=extra+1
    top=-core
    for _ in range((1<<17)-2048*keeps-1):
        child,top=top,tw.up(top)
        identity(top)
    stats('lower graph')
    # No new names for the internal start, value, length and cutoff.
    body=protect(sel,lambda *vs:tw.graph(top,*vs),V(3820),[tw.h,tw.B,tw.U,tw.b],17)
    W.syntax=unmap
    W.run=lambda path:None
    checkpoint=W.checkpoint
    carry=[fact(W.O,n) for n in range(1,extra+1)]
    def keep(facts,save):
        return checkpoint(carry+facts,save+[core,child])[extra:]
    W.checkpoint=keep
    return taken,body,extra


def build(depth,ntags):
    dest.mkdir(exist_ok=True)
    # Share equal support bitsets inside the generator only.
    old=W.syntax
    masks={}
    def compact(*a):
        n=old(*a)
        if n==len(W.expr)-1:
            m=W.masks[n]
            W.masks[n]=masks.setdefault(m,m)
        return n
    W.syntax=compact
    file=dest/('nested.lk' if depth==17 else 'pilot.lk')
    taken,inner,extra=resume(file)
    cat=read('catalog2.pkl')
    used=cat['used']
    cat['used']=used|taken
    sel=Selector(cat,ntags)
    cat['used']=used
    sel.inner=inner
    print('selector',len(sel.programs),sel.slots,flush=True)
    raw=sel.raw(depth,file)
    proof=sel.bundle(raw,depth)
    print('bundle number',proof.n,flush=True)
    adapt(sel,depth,extra)
    W.out.close()
    stats('bundle')


def adapt(sel,depth,extra):
    cat=sel.data
    make=protect(sel,fs.F,V(3820),[tw.h,tw.B,tw.U,tw.b],depth)
    graphs={}
    links=sel.calls.copy()
    for source,args in cat['graphs']:
        h,B,U,b,N,t,v,i,r,f=args
        n,vals=cat['entries'][i,r,f]
        if n>=len(sel.programs):continue
        g=make(n,*map(sel.source,[h,B,U,b,N,t,v,*vals]))
        graphs[source]=g
        links.append(('graph',source,g,identity(g)))
        if len(graphs)%500==0:stats('graphs',len(graphs))
    for x,s,t,q in read('eqs2.pkl'):
        if abs(q) not in graphs:continue
        var,old,new=map(sel.source,(x,s,t))
        f=graphs[abs(q)]*(1 if q>0 else -1)
        p=W.subst_lemma(var,f,old,new)
        u,v=sub(f,var,old),EQ(old,new)
        n=W.weak(p,{u,v}).n
        links.append(('eq',x,s,t,q,n))
    tables={}
    with (dest/'links.txt').open('w') as f:
        f.write((d/'links.txt').read_text())
        for *args,index in links:
            print(*args,tables.setdefault(index,extra+len(tables)+1),file=f)
    print('keep',*range(1,extra+1),*tables,file=W.out)
    (dest/'adapter.txt').write_text(f'{len(W.expr)-1} {len(tables)+extra}\n')


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if sys.argv[1]=='eqs':
        ids={x for x,_ in read('catalog2.pkl')['graphs']}
        with (d/'eqs2.pkl').open('wb') as f:pickle.dump(list(equations('certs/wphp.lk',ids)),f)
    else:build(int(sys.argv[1]),int(sys.argv[2]))
