"""One closed numeric index per occurrence. Selectors are bounded formulas.
No symbol introduced in this file survives in the primitive proof language.
"""
from functools import cache
from pathlib import Path
import pickle,os,sys,resource
from common import *
from leanless import leaf, tower as tw, fastsum as fs, enclose as enc
from leanless.leaf import Selector, stats
from leanless.tiny import some
from leanless.parallel import simultaneous
from leanless.orbit import tuplecode as tc
from proof.library.wide_schema import rule


def install():
    sys.path.insert(0,os.environ.get('ORBIT_TOOLS','/tmp/lk6/tools'))
    import _writer
    from leanless import fastwriter as fw
    fw.Expr.retain=lambda self,n,mask:_writer.retain(n,mask.to_bytes(1024,sys.byteorder))
    fw.install()
    for module in [sys.modules[__name__],sys.modules['leanless.parallel'],tc]:
        module.sub=W.sub
        module.line=W.line
    W.parallel_transport=True


def one_at(pr,*args):
    f=pr.f
    ls=[]
    for a in args:
        op,x,z=W.expr[-f]
        assert op=='E'
        ls.append((x,z,a))
        f=-W.sub(z,x,a)
    n=identity(f)
    for row in reversed(ls):n=W.line('ex',n,*row)
    return Fact(f,pr.ctx,W.line('cut',pr.n,n,pr.f))


renamed=dict(zip([480,481,482,500,3820,534,537],range(4096,4103)))


def hygienic():
    real=W.syntax
    def rename(op,*args):
        return real('v',renamed.get(args[0],args[0])) if op=='v' else real(op,*args)
    W.syntax=rename
    return real


def choose_many(target,xs,ls,p):
    levels=[]
    f=target
    for t,b in zip(xs,ls):
        op,x,g=W.expr[f]
        assert op=='E'
        n=W.sub(g,x,t)
        levels.append((f,t,b))
        f=-W.expr[-n][2]
    assert p.f==f
    for row in reversed(levels):p=give(*row,p)
    return p


class Packed(Selector):
    def __init__(self,data,ntags,real):
        self.data=data
        self.programs=data['programs'][:ntags]
        self.slots=max(x[3] for x in self.programs)
        assert self.slots<=1700
        self.var=lambda x:real('v',x)
        self.x,self.y=4106,4107
        self.inside=list(range(4200,4201+self.slots))
        self.outside=list(range(6100,6105+self.slots))
        self.index=4103
        self.parameter=4104

    @cache
    def mask(self,t,v,idx):
        fields=list(map(self.var,self.inside))
        code=tc.encode(fields)
        return some([(x,suc(idx)) for x in fields],
                    AND(EQ(code,idx),self.weight(t,v)))

    def packet(self,t,v):
        return self.mask(t,v,self.var(self.index))

    def decoder(self,t,v):
        small,unique=tc.algebra()
        fields=self.ins
        values=self.out[4:]
        idx=tc.encode(values)
        target=self.mask(t,v,idx)
        want=self.weight(t,v,True)
        def received(f,i=0):
            if i<len(fields):
                return get(f,fields[i],lambda _,data:received(data,i+1))
            same,seen=split(f)
            changes=tc.decode(unique,fields,values,same)
            render,pull=simultaneous(values,fields,list(map(flip,changes)))
            assert render(want)==seen.f
            return cut(seen,pull(want))
        to=intro(target,received(hyp(target)))
        stats('decoded')
        back=choose_many(target,values,tc.bounds(small,values),pair(refl(idx),hyp(want)))
        return gens([t,v],pair(to,intro(want,back)))

    def decode_rows(self,ready,variables):
        t,r=self.var(3906),self.var(3907)
        th=self.decoder(t,r)
        tbl={}
        for i,j in variables:
            a,b=split(at(th,i,j))
            neg,g=D.data(a)
            tbl[-neg,g]=use(a,hyp(-neg))
            tbl[g,-neg]=use(b,hyp(g))
        return tbl

    def actual(self,proof,values,depth):
        *head,i,r,f=values
        n,vals=self.data['entries'][i,r,f]
        args=list(map(self.source,[*head,*vals]))+[W.Z]*(self.slots-len(vals))
        return one_at(proof,*args)

    def generic(self,head):
        # The sealed graph has only eight external parameters.
        h,B,U,b,N,t,v,code=head
        f=self.sealed(t,v)
        for x,y in zip([*self.out[:4],tw.N,self.var(self.parameter)],[h,B,U,b,N,code]):
            f=W.sub(f,x,y)
        return f

    def raw(self,depth,path):
        fs.weight=self.packet
        tw.init(str(path),self.packet)
        for key in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
            setattr(fs,key,getattr(tw,key))
        stats('init')
        raw=fs.close(*fs.sum_proof(depth),depth)
        stats('raw')
        self.ins=list(map(self.var,self.inside))
        self.out=list(map(self.var,self.outside))
        sealed,graph=enc.closure(raw,self.packet,[self.var(self.index)],
                                [*self.out[:4],self.var(self.parameter)],depth)
        stats('sealed')
        self.sealed=graph
        code=tc.encode(self.out[4:])
        self.graph=cache(lambda t,v:W.sub(graph(t,v),self.var(self.parameter),code))
        head=[*self.out[:4],tw.N,tw.K]
        ready=one_at(sealed,*head,code)
        ivars=[(self.var(3906),self.var(k)) for k in (3907,3908,3909,3912)]
        tbl=self.decode_rows(ready,ivars)
        def make(op,*args):
            if op=='G':return self.graph(args[5],args[6])
            return W.syntax(op,*args)
        i,j=self.var(1703),self.var(1704)
        aligned=rule(make,W.sub,*head,i,j,self.weight(i,j,True),depth)
        plain=fs.change(ready,aligned,tbl)
        stats('translated')
        if getattr(self,'direct',False):return gen(self.out[4],plain)
        return gens([*head,*self.out[4:]],plain)


class Ordered(Packed):
    """Specialize common arguments first. Each earlier partial specialization
    then has literally identical syntax for every call sharing that prefix.
    Only the order of the final universal binders and their instances changes.
    """
    @cache
    def order(self,n):
        rows=[]
        for _,fields in self.data['calls']:
            *head,i,r,f=fields
            tag,xs=self.data['entries'][i,r,f]
            if n==tag:rows.append([*head,*xs,*([0]*(self.slots-len(xs)))])
        assert rows and len(rows[0])==self.slots+6
        cols=list(zip(*rows))
        unique=[len(set(c)) for c in cols]
        prefix=list(range(len(cols)))
        # Grow the coarsest refinement of the current grouping at each step.
        # Ties put padding first and the highly variable arguments last.
        partition=[0]*len(rows)
        answer=[]
        while prefix:
            def price(j):
                distinct=len(set(zip(partition,cols[j])))
                return distinct,unique[j],bool(cols[j][0]),j
            j=min(prefix,key=price)
            answer.append(j)
            prefix.remove(j)
            lookup={}
            partition=[lookup.setdefault(k,len(lookup)) for k in zip(partition,cols[j])]
        return answer

    def close_branch(self,n,xs,proof):
        return gens([xs[j] for j in self.order(n)],proof)

    def actual(self,proof,values,depth):
        *head,i,r,f=values
        n,vals=self.data['entries'][i,r,f]
        args=list(map(self.source,[*head,*vals]))+[W.Z]*(self.slots-len(vals))
        return one_at(proof,*(args[j] for j in self.order(n)))


def test(folder,depth,ntags):
    install()
    real=hygienic()
    with (folder/'level1.pkl').open('rb') as f:cat=pickle.load(f)
    sel=Packed(cat,ntags,real)
    output=folder/'first.lk'
    raw=sel.raw(depth,output)
    final=sel.bundle(raw,depth)
    W.out.name=str(output)
    W.finish(final)
    stats('end')


if __name__=='__main__':
    sys.setrecursionlimit(50000)
    test(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
