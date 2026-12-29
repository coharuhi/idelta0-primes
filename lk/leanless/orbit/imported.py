"""Specialize the earlier interval derivation line by line. Keep each
checkpoint's identity for the largest tower. The output has no substitution
rule for predicates and no reference to a theorem from another file.
"""
from array import array
from common import *
from leanless.leaf import stats


def replay(root,predicate):
    arity={op:i for i,ls in enumerate(('refl eq ind','w c or ex all','and cut')) for op in ls.split()}
    identities=root.with_suffix('.identity')
    record=(tuple(map(int,identities.read_text().split())) if identities.exists() else None)
    def proof(path):
        ns=array('i',[0])
        ps=array('i',[0])
        last=None
        def term(i):return ns[i] if i>0 else -ns[-i]
        import gzip
        stream=open(path,'rb') if path.is_file() else gzip.open(str(path)+'.gz','rb')
        with stream as f:
            for row in f:
                code,*rest=row.split()
                op=code.decode()
                args=list(map(int,rest))
                if len(op)==1 and op in 'v01+*R=<E|':
                    if op=='v':k=W.syntax(op,*args)
                    elif op=='R':k=predicate(*map(term,args))
                    else:k=W.syntax(op,*map(term,args))
                    ns.append(k)
                elif op=='goal':return term(args[0])
                elif op=='end':
                    if record is not None:
                        key,ref=record
                        W.identities[abs(ns[key])]=ps[ref]
                    return ps[args[0]]
                elif op=='keep':
                    if record is None:
                        assert len(args)==11 and args[9]==last[0]
                        tower=W.syntax('|',*last[1:])
                    else:assert len(args)==15
                    facts=W.checkpoint([W.fact(W.O,ps[i]) for i in args],[])
                    ps=array('i',[0]+[f.n for f in facts])
                    if record is None:W.identities[tower]=ps[10]
                    W.subst_lemma.cache_clear()
                    stats('imported checkpoint')
                elif op=='id':ps.append(W.identity(term(args[0])))
                elif op=='pa':ps.append(W.line(op,args[0],*map(term,args[1:])))
                elif op=='eq' and W.expr[abs(term(args[-1]))][0] not in ('<','=','R'):
                    x,s,t,q=map(term,args)
                    p=W.subst_lemma(x,q,s,t)
                    old,eq=W.sub(q,x,s),EQ(s,t)
                    n=W.weak(p,{eq,old}).n
                    if eq==old:n=W.line('w',n,-eq)
                    ps.append(n)
                else:
                    k=arity[op]
                    payload=list(map(term,args[k:]))
                    if op=='or':last=(len(ps),*payload)
                    ps.append(W.line(op,*[ps[i] for i in args[:k]],*payload))
        raise ValueError(path)
    line=proof(root.with_suffix('.lk'))
    stats('imported theorem')
    f=proof(root.with_suffix('.goal'))
    return W.fact(f,line)
