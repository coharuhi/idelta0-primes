"""Keep a literal identity for each closed portion of an earlier formula.
Headers are used only by the writer. Replay reads LK syntax and steps alone.
"""
from functools import cache
from pathlib import Path
import pickle,sys
from common import *
from leanless.orbit import packed,tuplecode
from leanless.orbit.load import load,list_plan
from leanless.leaf import stats


def skeleton(sel):
    terms=[sel.var(7900+i) for i in range(10 if sel.data['kind']=='g' else 8)]
    raw=sel.generic(terms)
    assert W.masks[abs(raw)]==sum(W.masks[t] for t in terms)
    names={x:i for i,x in enumerate(terms)}
    bits=W.masks[abs(raw)]
    saved={}
    @cache
    def visit(f):
        if f<0:return ('neg',visit(-f))
        if f in names:return ('arg',names[f])
        op,*xs=W.expr[f]
        if op in ('<','=','|','E','R','retained') and not W.masks[f]&bits:
            saved[f]=(W.masks[f],identity(f))
            return ('old',f)
        if op=='v':return (op,xs[0])
        return (op,*map(visit,xs))
    tree=visit(raw)
    if hasattr(sel,'layout'):return ((sel.slots,sel.layout),tree),saved
    return ((sel.slots,tree,'g') if len(terms)==10 else (sel.slots,tree)),saved


def arguments(spec,args,idx):
    if len(spec)==2:return [*args[:7],idx]
    h,B,U,b,pair,location,v=args[:7]
    op,n,c=W.expr[pair]
    op2,l,a=W.expr[location]
    assert op==op2=='+'
    return [h,B,U,b,n,c,l,a,v,idx]


def restore(spec,emit):
    slots,tree=spec[:2]
    layout=None
    if isinstance(slots,tuple):slots,layout=slots
    @cache
    def numeral(k):return W.Z if not k else suc(numeral(k-1))
    @cache
    def graph(tag,*args):
        data=list(args[7:])
        if layout is not None:
            from leanless.orbit.freecols import reorder
            data=reorder(layout[tag],data,W.Z)
        idx=tuplecode.encode([numeral(tag),*data,*([W.Z]*(slots-len(data)))])
        terms=arguments(spec,args,idx)
        seen={}
        def render(node):
            i=id(node)
            if i in seen:return seen[i]
            op,*tail=node
            if op=='old':x=tail[0]
            elif op=='arg':x=terms[tail[0]]
            elif op=='neg':x=-render(tail[0])
            elif op=='v':x=emit(op,*tail)
            else:x=emit(op,*map(render,tail))
            seen[i]=x
            return x
        return render(tree)
    return graph


def init(real,meta):
    start=W.run
    states=meta['saved']
    count=meta['extra']
    def run(path):
        start(path,meta['syntax'])
        W.proofs=count
        for i,(mask,n) in states.items():
            W.expr.retain(i,mask)
            W.identities[i]=n
    W.run=run
    original=W.checkpoint
    def keep(facts,save):
        # The previous entries stay in place at every tower checkpoint.
        keep_extra=[packed.tw.pre] if save else []
        result=original([W.fact(W.O,j+1) for j in range(count)]+list(facts),list(save)+keep_extra)[count:]
        for i,(_,n) in states.items():W.identities[i]=n
        return result
    W.checkpoint=keep
    previous=[(size,restore(data,real)) for size,data in meta['graphs']]
    @cache
    def inner(n,*args):
        for size,call in previous:
            if n<size:return call(n,*args)
            n-=size
        raise KeyError(n)
    return inner


def finish(sel,meta,out,prev):
    spec,retained=skeleton(sel)
    graph=restore(spec,sel.var_as_syntax)
    data=sel.data
    results={}
    refs=sel.calls.copy()
    for i,values in data['graphs']:
        tag,vs=data['entries'][values[-3:]]
        head=values[:7]
        args=list(map(sel.source,[*head,*vs]))
        f=graph(tag,*args)
        if len(results)<3:
            values0=[*args[7:],*([W.Z]*(sel.slots-len(vs)))]
            if hasattr(sel,'layout'):
                from leanless.orbit.freecols import reorder
                values0=reorder(sel.layout[tag],args[7:],W.Z)
            code=tuplecode.encode([sel.num(tag),*values0])
            assert sel.generic(arguments(spec,args,code))==f
        results[i]=f
        refs.append(('graph',i,f,identity(f)))
        if len(results)%2000==0:stats('graphs',len(results))
    stats('identities',len(results))
    for k,(x,s,t,f) in enumerate(data['eq']):
        arg,u,v=map(sel.source,(x,s,t))
        g=results[abs(f)]*(1 if f>0 else -1)
        p=W.subst_lemma(arg,g,u,v)
        old,eq=W.sub(g,arg,u),EQ(u,v)
        n=W.weak(p,{eq,old}).n
        if eq==old:n=W.line('w',n,-eq)
        refs.append(('eq',x,s,t,f,n))
        if (k+1)%200==0:
            stats('equality',k+1)
            W.subst_lemma.cache_clear()
    # The next writer is allowed to refer only to these primitive sequents.
    extra=meta['extra']
    table={}
    def new(n):return table.setdefault(n,extra+len(table)+1)
    with (out/'links.txt').open('w') as lines:
        if prev is not None:lines.write((prev/'links.txt').read_text())
        for *fields,n in refs:print(*fields,new(n),file=lines)
    for i,(mask,n) in retained.items():meta['saved'][i]=mask,new(n)
    print('keep',*range(1,extra+1),*table,file=W.out)
    meta['extra']+=len(table)
    meta['syntax']=len(W.expr)-1
    meta['graphs'].append((len(sel.programs),spec))
    W.out.close()
    with (out/'adapter.txt').open('w') as f:print(meta['syntax'],meta['extra'],file=f)
    with (out/'support.pkl').open('wb') as f:pickle.dump(meta,f)
    stats('layer end',meta['syntax'],meta['extra'],len(retained))


def main(folder,n,depth,path):
    packed.install()
    import os
    if os.getenv('ORBIT_CONTEXT')=='1':
        from leanless.orbit import context
        packed.fs.build=context.build
    elif os.getenv('ORBIT_SPINE')=='1':
        from leanless.orbit import spine
        packed.fs.build=spine.build
    elif os.getenv('ORBIT_REPLY')=='1':
        from leanless.orbit import reply
        packed.fs.build=reply.build
    elif os.getenv('ORBIT_TAPE')=='1':
        from leanless.orbit import tape
        packed.fs.build=tape.build
    elif os.getenv('ORBIT_GUARD')=='1':
        from leanless.orbit import guarded
        packed.fs.build=guarded.build
    real=packed.hygienic()
    plan=list_plan(folder)
    data=load(folder/f'level{n}.txt')
    output=folder/str(n)
    output.mkdir(exist_ok=True)
    prev=folder/str(n-1) if n>1 else None
    if prev:
        with (prev/'support.pkl').open('rb') as f:meta=pickle.load(f)
    else:meta={'syntax':0,'extra':0,'graphs':[],'saved':{}}
    inner=init(real,meta)
    assert data['kind']==plan[n-1][0]
    cls=packed.Ordered if (os.getenv('ORBIT_SPINE')=='1' or os.getenv('ORBIT_CONTEXT')=='1') else packed.Packed
    if os.getenv('ORBIT_COLUMNS')=='1':
        from leanless.orbit.freecols import Common
        cls=Common
    if data['kind']=='g':
        from leanless.orbit.trees import Forest
        cls=Forest
    sel=cls(data,len(data['programs']),real)
    sel.x+=2*(n-1)
    sel.y+=2*(n-1)
    if n>1:sel.index=4150+n
    offset=sum(k+1 for _,_,k in plan[:n-1])
    sel.inside=[x+offset for x in sel.inside]
    assert sel.inside[-1]<sel.outside[0]
    sel.inner=inner
    sel.var_as_syntax=real
    raw=sel.raw(depth,path)
    p=sel.bundle(raw,depth)
    print('covered',p.n,p.f,flush=True)
    finish(sel,meta,output,prev)


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
