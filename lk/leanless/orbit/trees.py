"""Specialize the interval theorem to a family of graph predicates."""
from leanless.orbit.packed import *
from leanless.orbit import envelope as en, imported


class Forest(Packed):
    def raw(self,depth,path):
        W.run(str(path))
        W.subst_lemma=cache(W.subst_lemma)
        self.ins=list(map(self.var,self.inside))
        self.out=list(map(self.var,self.outside))
        root=Path(os.environ.get('WPHP_WORK','/tmp/lk6'))/'index15'
        predicate=cache(lambda x,s:self.mask(x,W.Z,s))
        result=imported.replay(root,predicate)
        W.run=lambda path:None
        setup(path)
        stats('initial')
        # A long final run can remain above the last checkpoint. Build
        # any missing identities bottom-up to keep Python's stack shallow.
        pending=[abs(result.f)]
        while pending:
            f=pending.pop()
            if f in W.identities:continue
            op,*fields=W.expr[f]
            kids=[abs(j) for j in (fields if op=='|' else fields[1:] if op=='E' else ()) if abs(j) not in W.identities]
            if kids:
                pending.append(f)
                pending.extend(kids)
            else:W.identity(f)
        stats('identities ready')
        self.theta=self.var(self.parameter)
        self.axes=[*self.out[:4],*en.names(6400,2)]
        proof,self.sealed,self.guards=en.prepare(result,self.theta,self.axes,lambda x:predicate(x,self.theta))
        stats('aliased')
        code=tc.encode(self.out[4:])
        ready=one_at(proof,*self.axes,code)
        ivars=[(self.var(k),W.Z) for k in (2262,2263)]
        tbl=self.decode_rows(ready,ivars)
        self.atgraph=lambda l,a,v:self.sealed(code,*self.axes,l,a,v)
        aligned=en.claims(*self.axes[-2:],self.atgraph,lambda x:self.weight(x,W.Z,True))
        plain=fs.change(ready,chain(*self.guards,aligned),tbl)
        stats('translated')
        return gens([*self.axes,*self.out[4:]],plain)

    def generic(self,head):
        *params,code=head
        return self.sealed(code,*params)

    def branch(self,p,n,depth):
        x,y=self.var(self.x),self.var(self.y)
        j,*slots=self.out[4:]
        idx=self.num(n)
        code=self.program(n,True)
        start=one_at(p,*self.axes,idx,*slots)
        t=self.var(3906)
        guard=self.weight(t,W.Z,True,idx)
        actual=W.sub(W.sub(code,x,t),y,W.Z)
        steps=split(hyp(guard),len(self.programs))
        chosen=use(steps[n],refl(idx))

        def extract(f,z):
            _,var,body=W.expr[f.f]
            base=-W.expr[W.expr[-body][2]][2]
            def got(_,p):
                eq0,ff=split(p)
                a,v=D.data(eq0)
                return cut(eq0,cut(ff,W.subst_lemma(var,base,a,v)))
            return get(f,z,got)
        pr=extract(extract(chosen,self.var(6670)),self.var(6671))
        assert pr.f==actual
        branch=[]
        for k,r0 in enumerate(steps):
            _,neg,yes=W.expr[r0.f]
            if k==n:v=fs.enter(yes,hyp(actual),2)
            else:v=absurd(self.false_eq(n,k),hyp(-neg),yes)
            branch.append(intro(-neg,v))
        both=gen(t,pair(intro(guard,pr),intro(actual,pack(*branch))))
        tbl={}
        for i in [self.var(2262),self.var(2263)]:
            a,b=split(at(both,i))
            l,r=D.data(a)
            tbl[-l,r]=use(a,hyp(-l))
            tbl[r,-l]=use(b,hyp(r))
        def rate(*args):return W.sub(self.atgraph(*args),j,idx)
        claims=en.claims(*self.axes[-2:],rate,lambda k:W.sub(actual,t,k))
        body=fs.change(start,chain(*self.guards,claims),tbl)
        return gens([*self.axes,*slots],body)
