"""Specialize the entire doubling proof at a finite product of the given relation.

The --tail option produces a separate rescaling lemma for fast tests.
The ordinary mode substitutes in every inference of the large proof as well.
"""
import argparse,sys,hashlib
from pathlib import Path
from array import array
from functools import cache
from amplify import *
import inst

root=Path(__file__).resolve().parent
class Sharing(list):
    """Compute free-variable masks of imported formulas only when queried.

    Every expression still goes into the same structural interning table.
    The great majority of old formulas pass through with remapped indices.
    """
    def __init__(self,xs):
        super().__init__(xs)
        self.memo={}
    def append(self,x):super().append(self.memo.setdefault(x,x))
    def __getitem__(self,i):
        m=super().__getitem__(i)
        if m is None:
            op,*args=W.expr[i]
            if op in ('S','G'):
                *terms,a,b,body=args
                m=self[abs(body)] & ~(self[a]|self[b])
                for t in terms:m|=self[t]
            else:
                a,b=args
                lhs,rhs=self[abs(a)],self[abs(b)]
                m=rhs & ~lhs if op=='E' else lhs|rhs
            self[i]=self.memo.setdefault(m,m)
        return m

def relay_formula(op,*args):
    key=(op,*args)
    if key not in W.names:
        W.names[key]=len(W.expr)
        W.expr.append(key)
        W.masks.append(None)
        print(*key,file=W.out)
    return W.names[key]

def unused():
    pool=set(map(int,(root/'spare').read_text().split()))
    for name in ['restrict','product_step']:
        with (root/'certs'/(name+'.lk')).open() as f:
            for row in f:
                if row.startswith('v '):pool.discard(int(row[2:]))
    return sorted(pool)

class Layer:
    def __init__(self,prior,slots):
        self.prior=prior
        self.slots=slots
        self.m=square(prior.m)
        self.b=square(prior.b)
    @cache
    def read(self,x,y):
        m,b=self.prior.m,self.prior.b
        i,j,k,l=map(V,self.slots)
        first=self.prior.read(i,k)
        second=self.prior.read(j,l)
        body=conj(EQ(x,code(m,i,j)),EQ(y,code(b,k,l)),first,second)
        return Bex(i,m,Bex(j,m,Bex(k,b,Bex(l,b,body))))

class Ground:
    def __init__(self,x,y):self.m,self.b=V(x),V(y)
    def read(self,x,y):return R(x,y)

def stream(path,rel):
    """Lift inferences, keeping every reference reset of the input."""
    arity={op:i for i,ops in enumerate(('id refl eq pa ind sum wide','w c or ex all','and cut'))
           for op in ops.split()}
    nodes=array('i',[0])
    proofs=[0]
    def remap(i):return nodes[i] if i>0 else -nodes[-i]
    with path.open(encoding='ascii') as f:
        for i,row in enumerate(f,1):
            if i%5000000==0:print('input row',i,'output inferences',W.total_lines,flush=True)
            op,*fields=row.split()
            args=list(map(int,fields))
            if op in ('0','1','v','+','*','=','<','R','S','G','|','E'):
                if op=='v':e=V(args[0])
                elif op=='R':e=rel(*map(remap,args))
                elif op in ('|','E','S','G'):e=relay_formula(op,*map(remap,args))
                else:e=W.syntax(op,*map(remap,args))
                nodes.append(e)
            elif op=='keep':
                print('keep',*[proofs[j] for j in args],file=W.out)
                W.proofs=len(args)
                W.identities.clear()
                proofs=list(range(len(args)+1))
            elif op=='end':return proofs[args[0]]
            elif op=='pa':proofs.append(W.line(op,args[0],*map(remap,args[1:])))
            elif op=='id':proofs.append(W.identity(remap(args[0])))
            elif op=='eq' and W.expr[abs(remap(args[3]))][0] not in ('=','<','R','S','G'):
                x,s,t,body=map(remap,args)
                p=W.subst_lemma(x,body,s,t)
                old,eq=W.sub(body,x,s),W.EQ(s,t)
                n=W.weak(p,{eq,old}).n
                if eq==old:n=W.line('w',n,-eq)
                proofs.append(n)
            else:
                k=arity[op]
                proofs.append(W.line(op,*[proofs[j] for j in args[:k]],*map(remap,args[k:])))
    raise ValueError('incomplete proof')

def prove(depth,path,rel=R):
    names=unused()
    if depth<0 or 2+4*depth>len(names):raise ValueError('not enough distinct variable names')
    print('free variables',names[:2],'depth',depth,flush=True)
    levels=[Ground(*names[:2])]
    levels[0].read=rel
    for k in range(depth):levels.append(Layer(levels[-1],names[2+4*k:6+4*k]))
    d=[W.O]
    for _ in range(depth):d.append(twice(d[-1]))
    m,b=levels[0].m,levels[0].b
    last=levels[-1]
    x=V(141)
    conclusion=A(x,chain(LT(W.Z,x),total(twice(x),x,last.read),collision(twice(x),x,last.read)))
    core=hyp(conclusion) if path is None else W.fact(conclusion,stream(path,last.read))
    pr=W.at(W.use(inst.copy('restrict',last.read),core),last.m,last.b)
    for k in reversed(range(depth)):
        src=levels[k]
        local=dict(zip(range(150,154),levels[k+1].slots))
        raw=inst.copy('product_step',src.read,lambda v:local.get(v,v))
        step=W.at(raw,d[depth-k-1],src.m,src.b)
        pr=W.use(step,pr)
    if pr.f!=target(d[-1],m,b,rel):raise ValueError('unexpected product conclusion')
    if path is None:pr=intro(conclusion,pr)
    return gens([m,b],pr)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('depth',type=int)
    parser.add_argument('output',type=Path)
    opt=parser.add_mutually_exclusive_group(required=True)
    opt.add_argument('--proof',type=Path)
    opt.add_argument('--tail',action='store_true')
    arg=parser.parse_args()
    if arg.output.suffix!='.lk':raise ValueError('use a new .lk file')
    if arg.proof and arg.proof.resolve()==arg.output.resolve():raise ValueError('choose a separate output')
    sys.setrecursionlimit(100000)
    W.run(str(arg.output))
    W.masks=Sharing(W.masks)
    pr=prove(arg.depth,arg.proof)
    emit_lk.finish(str(arg.output),pr)
if __name__=='__main__':main()
