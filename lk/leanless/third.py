"""Generate third-layer proof steps after a two-layer run. The proof checker
never reads Python data or object metadata. It sees every primitive step.
"""
import sys,pickle
from pathlib import Path
from functools import cache
from common import *
from leanless import leaf, tower as tw, fastsum as fs, nested
from leanless.leaf import Selector,stats
from leanless.adapter import equations
from leanless.nested import protect,read
import resource
d,e,out=map(Path,['certs/large','certs/deeper','certs/third'])


def classify():
    from leanless.catalog import Catalog
    entries={}
    sizes=[]
    for name in ('catalog.pkl','catalog2.pkl'):
        cat=read(name)
        for k,(i,xs) in cat['entries'].items():
            assert k not in entries
            entries[k]=(len(sizes)+i,xs)
        sizes.extend(a[-1] for a in cat['programs'])
        del cat
    c=Catalog(d/'leaf3.pkl',{'entries':entries})
    c.verify()
    assert all(sizes[data[0]]==len(data)-8 for op,data in c.dag.values() if op=='S')
    c.signatures.clear()
    c.groups.clear()
    with (d/'catalog3.pkl').open('wb') as f:pickle.dump(c.__dict__,f)
    ids={x for x,_ in c.graphs}
    with (d/'eqs3.pkl').open('wb') as f:pickle.dump(list(equations('certs/wphp.lk',ids)),f)


def lower(path, base):
    first=int((e/'core.txt').read_text().split()[2])
    syntax,keeps,second,i2,i1,extra=map(int,(out/'core.txt').read_text().split())
    assert (syntax,extra)==tuple(map(int,(e/'adapter.txt').read_text().split()))
    print('handoff',syntax,extra,i1,i2,first,second,flush=True)
    (out/'carry.txt').write_text(f'{i1} {i2}\n')
    unmap=W.syntax
    fixed=set()
    temp=set()
    retain=[]
    roots=[]
    saved=[]
    start=W.run
    def begin(path):
        start(path,syntax)
        W.proofs=extra+2
    W.run=begin
    sub0=W.subst_lemma
    @cache
    def inner(n,*args):
        for size,call in saved:
            if n<size:return call(n,*args)
            n-=size
        raise ValueError(n)
    for k,(nm,core) in enumerate(zip(['catalog.pkl','catalog2.pkl'],[first,second])):
        data=read(nm)
        data['used']=data['used']|fixed
        sel=Selector(data,len(data['programs']))
        fixed.update(W.syntax.taken|set(sel.inside)|{sel.x,sel.y})
        temp.update(sel.outside)
        if k:sel.inner=inner
        tw.init(str(path),sel.weight)
        W.run=lambda path:None
        W.subst_lemma=sub0
        mask=W.masks[abs(tw.up(tw.small))]
        if hasattr(W.expr,'retain'):W.expr.retain(core,mask)
        else:
            W.expr[core]=('retained',)
            W.masks[core]=mask
        W.identities[core]=extra+1+k
        top=-core
        for _ in range((1<<17)-2048*keeps-1):
            child,top=top,tw.up(top)
            identity(top)
        retain.extend([core,child])
        body=protect(sel,lambda *vs,top=top:tw.graph(top,*vs),V(3820),[tw.h,tw.B,tw.U,tw.b],17)
        saved.append((len(sel.programs),body))
        W.syntax=unmap
        stats('restored',nm)
    checkpoint=W.checkpoint
    carry=[fact(W.O,n) for n in range(1,extra+1)]
    def keep(facts,save):
        reuse=[tw.pre] if getattr(W,'parallel_transport',False) else []
        return checkpoint(carry+facts,save+retain+reuse)[extra:]
    W.checkpoint=keep
    return fixed,temp,inner,extra


def select(cat,fixed,temp,inner,ntags):
    used=cat['used']
    roots={xs[0] for op,xs in cat['dag'].values() if op=='v'}
    slots=max(t[3] for t in cat['programs'][:ntags])
    old=leaf.names
    def separate(data):
        holes,var=old(data)
        permanent=[next(holes) for _ in range(3+slots)]
        reserved=set(range(124))|set(range(3906,3913))|{2000,*range(1700,1706)}
        for nm in ['seed','grow','clip']:
            reserved.update(int(row[2:]) for row in open('certs/'+nm+'.lk') if row[:2]=='v ')
        borrow=sorted(used-roots-reserved-fixed-temp)
        assert len(borrow)>=slots+5
        return iter(permanent+borrow),var
    cat['used']=used|fixed
    leaf.names=separate
    sel=Selector(cat,ntags)
    leaf.names=old
    sel.inner=inner
    cat['used']=used
    return sel


def build(depth,ntags,path,fast=False):
    if fast:
        from leanless.fastwriter import install
        install()
    else:
        old=W.syntax
        masks={}
        def compact(*a):
            n=old(*a)
            if n==len(W.expr)-1:
                m=W.masks[n]
                W.masks[n]=masks.setdefault(m,m)
            return n
        W.syntax=compact
    fixed,temp,inner,extra=lower(path,out)
    cat=read('catalog3.pkl')
    sel=select(cat,fixed,temp,inner,ntags)
    stats('selector',len(sel.programs),sel.slots)
    raw=sel.raw(depth,path)
    proof=sel.bundle(raw,depth)
    print('bundle number',proof.n,'root',proof.f,flush=True)
    nested.d=e
    nested.dest=out
    nested.read=lambda name:pickle.loads((d/'eqs3.pkl').read_bytes()) if name=='eqs2.pkl' else read(name)
    nested.adapt(sel,depth,extra)
    W.out.close()
    stats('3rd layer')


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    if 'parallel' in sys.argv:
        W.parallel_transport=True
        out=Path('certs/short3')
        out.mkdir(exist_ok=True)
        (out/'core.txt').write_bytes(Path('certs/third/core.txt').read_bytes())
    out.mkdir(exist_ok=True)
    if sys.argv[1]=='classify':classify()
    else:build(int(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]),'fast' in sys.argv)
