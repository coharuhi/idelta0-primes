"""Layers with short sums only. Each run emits one further block of literal LK.
A header in a side file tells the untrusted generator where the retained
formula identities are. None of that data goes into the checking kernel.
"""
from functools import cache
from pathlib import Path
import pickle
import sys
import resource
from common import *
from leanless import leaf, tower as tw, fastsum as fs, nested, third
from leanless.leaf import Selector, stats
from leanless.nested import protect, read

src=Path('certs/regular')
dest=[None,Path('certs/large'),Path('certs/deeper'),Path('certs/short3'),
      *(src/str(k) for k in (4,5,6))]

def numbers(f):return [int(i) for i in f.read_text().split()]

def load(n):
    if n<=3:return read('catalog'+(str(n) if n>1 else '')+'.pkl')
    with (src/f'catalog{n}.pkl').open('rb') as f:return pickle.load(f)

@cache
def active():
    names=set()
    for i in range(4,7):
        with (src/f'leaf{i}.pkl').open('rb') as f:
            a,b,c,g=pickle.load(f)
        names.update(xs[0] for op,xs in g.values() if op=='v')
    return names

def make_selector(i,data,fixed,temp,inner):
    before=set(data['used'])
    count=len(data['programs'])
    if i<=2:
        data['used']=before|fixed
        sel=Selector(data,count)
        if i==2:sel.inner=inner
    elif i==3:
        sel=third.select(data,fixed,temp,inner,count)
    else:
        # The seven frame/tactic names still have to be disjoint even if
        # only some slots are needed in a particular template.
        # Prefer globally absent names, then the names absent from the entire
        # remaining short-only sublanguage. All substitutions are replayed.
        old=leaf.names
        def supply(cat):
            reserve=set(range(124))|set(range(3906,3913))|{2000,*range(1700,1706)}
            for nm in ['seed','grow','clip']:
                reserve.update(int(row[2:]) for row in open('certs/'+nm+'.lk') if row[:2]=='v ')
            pool=(set(range(4096))-reserve-active()-fixed-temp)
            holes=sorted(pool,key=lambda x:(x in before,x))
            print('names',i,'globally fresh',len(pool-before),'available',len(holes),flush=True)
            take=iter(holes)
            rename={x:next(take) for x in [480,481,482,500,3820,534,537]}
            emit=W.syntax
            def change(op,*args):
                return emit('v',rename.get(args[0],args[0])) if op=='v' else emit(op,*args)
            W.syntax=change
            change.taken=set(rename.values())
            return take,lambda x:emit('v',x)
        leaf.names=supply
        try:sel=Selector(data,count)
        finally:leaf.names=old
        sel.inner=inner
    data['used']=before
    fixed.update(W.syntax.taken|set(sel.inside)|{sel.x,sel.y})
    temp.update(sel.outside)
    return sel


def run(k,depth,output):
    from leanless.fastwriter import install
    install()
    W.parallel_transport=True
    saved=[]
    @cache
    def inner(n,*args):
        for size,call in saved:
            if n<size:return call(n,*args)
            n-=size
        raise ValueError(n)
    out=dest[k]
    out.mkdir(exist_ok=True,parents=True)
    cores=[numbers(dest[2]/'core.txt')[2],numbers(dest[3]/'core.txt')[2]]
    for i in range(3,k):
        syntax,extra,id0,pre,*proofs=numbers(src/f'resume{i}.txt')
        assert len(proofs)==i and [syntax,extra]==numbers(dest[i]/'adapter.txt')
        cores.append(id0)
    print('handoff',syntax,extra,cores,proofs,flush=True)
    (out/'carry.txt').write_text(' '.join(map(str,proofs))+'\n')
    start=W.run
    def begin(path):
        start(path,syntax)
        W.proofs=extra+k-1
    W.run=begin
    sub0=W.subst_lemma
    orig=W.syntax
    fixed=set()
    temp=set()
    retain=[]
    for i,core in enumerate(cores,1):
        sel=make_selector(i,load(i),fixed,temp,inner)
        tw.init(str(output),sel.weight)
        W.run=lambda path:None
        W.subst_lemma=sub0
        W.expr.retain(core,W.masks[abs(tw.up(tw.small))])
        W.identities[core]=extra+i
        top=-core
        for _ in range((1<<17)-2048*63-1):
            child,top=top,tw.up(top)
            identity(top)
        retain.extend([core,child])
        body=protect(sel,lambda *vs,top=top:tw.graph(top,*vs),V(3820),[tw.h,tw.B,tw.U,tw.b],17)
        saved.append((len(sel.programs),body))
        W.syntax=orig
        stats('restored',i)
    checkpoint=W.checkpoint
    carry=[fact(W.O,n) for n in range(1,extra+1)]
    def keep(facts,save):
        ans=checkpoint(carry+facts,save+retain+[tw.pre])[extra:]
        resume=[abs(save[0]),W.identities[abs(tw.pre)],*(W.identities[abs(core)] for core in cores),W.identities[abs(save[0])]]
        keep.resume=resume
        return ans
    W.checkpoint=keep
    sel=make_selector(k,load(k),fixed,temp,inner)
    stats('selector',len(sel.programs),sel.slots)
    raw=sel.raw(depth,output)
    proof=sel.bundle(raw,depth)
    print('bundle number',proof.n,'root',proof.f,flush=True)
    if depth==17:(out/'root.txt').write_text(f'{-proof.f} {len(sel.calls)}\n')
    if depth!=17:
        W.out.close()
        stats('pilot end')
        return
    nested.d=dest[k-1]
    nested.dest=out
    nested.read=lambda name:pickle.loads((src/f'eqs{k}.pkl').read_bytes()) if name=='eqs2.pkl' else read(name)
    nested.adapt(sel,depth,extra)
    W.out.close()
    print('resume:',*keep.resume)
    record=numbers(out/'adapter.txt')+keep.resume
    (src/f'resume{k}.txt').write_text(' '.join(map(str,record))+'\n')
    stats('layer',k)

if __name__=='__main__':
    sys.setrecursionlimit(50000)
    run(int(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))
