"""One selector for the innermost sums of the actual free-relation proof."""
from common import *
from leanless import fastsum as fs, tower as tw, enclose as enc
from proof.library.wide_schema import rule
from functools import cache
from pathlib import Path
import pickle
import sys
import resource


def stats(*args):
    print(*args,W.total_lines,'steps',len(W.expr),'nodes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,'MiB',flush=True)


def names(catalog):
    taken=set(catalog['used'])|set(range(124))|set(range(3906,3913))|{2000,*range(1700,1706)}
    for nm in ['seed','grow','clip']:
        taken.update(int(row[2:]) for row in open('certs/'+nm+'.lk') if row[:2]=='v ')
    holes=iter(sorted(set(range(4096))-taken))
    avoid=[480,481,482,500,3820,534,537]
    # Source syntax is left untouched. Move only generator names that will
    # become internal binders, so external terms can have any original names.
    rename={x:next(holes) for x in avoid}
    emit=W.syntax
    def mapped(op,*args):
        return emit('v',rename.get(args[0],args[0])) if op=='v' else emit(op,*args)
    W.syntax=mapped
    mapped.taken=set(rename.values())
    return holes,lambda i:emit('v',i)


class Selector:
    def __init__(self,data,ntags):
        self.data=data
        self.programs=data['programs'][:ntags]
        self.slots=max(x[3] for x in self.programs)
        spare,self.var=names(data)
        self.x,self.y=next(spare),next(spare)
        self.inside=[next(spare) for _ in range(1+self.slots)]
        self.outside=[next(spare) for _ in range(5+self.slots)]

    @cache
    def source(self,n):
        if n<0:return -self.source(-n)
        op,xs=self.data['dag'][n]
        if op=='v':return self.var(xs[0])
        if op=='S':return self.inner(xs[0],*map(self.source,xs[1:]))
        return W.syntax(op,*map(self.source,xs))

    @cache
    def program(self,n,external):
        i,r,e,m=self.programs[n]
        nums=self.outside[5:] if external else self.inside[1:]
        if hasattr(self,'coordinates'):nums=self.coordinates(n,nums)
        cache0={}
        def render(node):
            key=id(node)
            if key in cache0:return cache0[key]
            op,*args=node
            if op in ('fixed','v'):k=self.source(args[0])
            elif op=='slot':k=self.var(nums[args[0]])
            elif op=='neg':k=-render(args[0])
            elif op=='S':k=self.inner(args[0],*map(render,args[1:]))
            elif op=='E':k=E(self.source(args[0]),render(args[1]))
            else:k=W.syntax(op,*map(render,args))
            cache0[key]=k
            return k
        return sub(sub(render(e),self.source(i),self.var(self.x)),self.source(r),self.var(self.y))

    @cache
    def num(self,j):
        return W.Z if not j else suc(self.num(j-1))

    @cache
    def weight(self,t,v,external=False,j=None):
        if j is None:j=self.var(self.inside[0] if not external else self.outside[4])
        x,y=self.var(self.x),self.var(self.y)
        return conj(*(IF(EQ(j,self.num(n)),tw.let(x,t,tw.let(y,v,self.program(n,external))))
                    for n in range(len(self.programs))))

    def raw(self,depth,path):
        fs.weight=self.weight
        tw.init(str(path),self.weight)
        for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
            setattr(fs,name,getattr(tw,name))
        stats('init')
        raw=fs.close(*fs.sum_proof(depth),depth)
        stats('raw')
        self.ins=list(map(self.var,self.inside))
        self.out=list(map(self.var,self.outside))
        sealed,self.graph=enc.closure(raw,self.weight,self.ins,self.out,depth)
        stats('sealed')
        return sealed


    @cache
    def false_eq(self,n,k):
        if n>k:
            e=hyp(EQ(self.num(n),self.num(k)))
            return prove_by_contra(e.f,flip(e),self.false_eq(k,n))
        if n>=k:raise ValueError((n,k))
        x,y=self.num(n),self.num(k)
        l=at(D.gt,x)
        for i in range(n+1,k):l=lt_trans(l,at(D.gt,self.num(i)))
        e=hyp(EQ(x,y))
        return prove_by_contra(e.f,D.L(e,l),pa(15,y))

    def branch(self,p,n,depth):
        x,y=self.var(self.x),self.var(self.y)
        H,B,U,b,j,*slots=self.out
        size,cap=tw.N,tw.K
        idx=self.num(n)
        code=self.program(n,True)
        us=[H,B,U,b,size,cap]
        t,r=self.var(3906),self.var(3907)
        start=at(p,idx) if getattr(self,'direct',False) else at(p,*us,idx,*slots)
        guard=self.weight(t,r,True,idx)
        actual=sub(sub(code,x,t),y,r)
        steps=split(hyp(guard),len(self.programs))
        chosen=use(steps[n],refl(idx))

        def extract(g):
            def see(z,f):
                _,var,body=W.expr[f.f]
                base=-W.expr[W.expr[-body][2]][2]
                # The original formal variable is fresh for the literal.
                def got(_,p):
                    eq0,ff=split(p)
                    a,v=D.data(eq0)
                    return cut(eq0,cut(ff,subst_lemma(var,base,a,v)))
                return get(f,z,got)
            return see(self.var(65),see(self.var(66),g))

        pr=extract(chosen)
        assert pr.f==actual
        branch=[]
        for k,r0 in enumerate(steps):
            _,neg,yes=W.expr[r0.f]
            if k==n:
                v=fs.enter(yes,hyp(actual),2)
            else:
                v=absurd(self.false_eq(n,k),hyp(-neg),yes)
            branch.append(intro(-neg,v))
        both=gens([t,r],pair(intro(guard,pr),intro(actual,pack(*branch))))
        tbl={}
        for var in map(self.var,[3907,3908,3909,3912]):
            a1,a2=split(at(both,t,var))
            old,new=sub(guard,r,var),sub(actual,r,var)
            tbl[old,new]=use(a1,hyp(old))
            tbl[new,old]=use(a2,hyp(new))
        def mk(op,*args):
            if op=='G':return sub(self.graph(args[5],args[6]),j,idx)
            return W.syntax(op,*args)
        target=rule(mk,sub,*us,x,y,code,depth)
        return self.close_branch(n,[*us,*slots],fs.change(start,target,tbl))

    def close_branch(self,n,xs,proof):
        return gens(xs,proof)

    def actual(self,proof,values,depth):
        *head,i,r,f=values
        n,vals=self.data['entries'][i,r,f]
        args=list(map(self.source,[*head,*vals]))+[W.Z]*(self.slots-len(vals))
        # One cut with the general theorem. No identity for intermediate
        # universal closures is needed.
        g=proof.f
        levels=[]
        for term in args:
            _,x,z=W.expr[-g]
            levels.append((x,z,term))
            g=-sub(z,x,term)
        n0=identity(g)
        for row in reversed(levels):n0=line('ex',n0,*row)
        out=fact(g,line('cut',proof.n,n0,proof.f))
        H,B,U,b,j,*slots=self.out
        sublist=list(zip([H,B,U,b,tw.N,tw.K,*slots],args))
        def mk(op,*xs):
            if op!='G':return W.syntax(op,*xs)
            raw=sub(self.graph(xs[5],xs[6]),j,self.num(n))
            for x0,a0 in sublist:raw=sub(raw,x0,a0)
            return raw
        expected=rule(mk,sub,*map(self.source,values),depth)
        assert expected==g,(show(expected),show(g))
        return out

    def bundle(self,p,depth):
        bytag={}
        self.calls=[]
        results=[]
        for m,(offset,values) in enumerate(self.data['calls']):
            n=self.data['entries'][values[-3:]][0]
            if n>=len(self.programs):continue
            if n not in bytag:
                bytag[n]=self.branch(p,n,depth)
            result=self.actual(bytag[n],values,depth)
            results.append(result)
            self.calls.append(('call',offset,result.n))
            W.sub.cache_clear()
            W.subst_lemma.cache_clear()
            if len(results)%10==0:stats('applied',len(results))
        stats('applied all',len(results),'calls via',len(bytag),'tags')
        # A certificate for the conjunction of the universal closures of
        # the individual rules. Each component is obtained by its own cut.
        def close(pr):
            mask=W.masks[abs(pr.f)]
            names=[self.var(i) for i in sorted(self.data['used']) if mask>>i&1]
            return gens(names,pr)
        return pack(*map(close,results))


def main(depth,ntags):
    with open('certs/large/catalog.pkl','rb') as src:catalog=pickle.load(src)
    sel=Selector(catalog,ntags)
    p=sel.raw(depth,Path('certs/large/'+('leaves' if depth==17 else 'bundle')+'.lk'))
    W.finish(sel.bundle(p,depth))
    stats('end')


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    main(int(sys.argv[1]),int(sys.argv[2]))
