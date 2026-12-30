"""Convert a set-LK proof into a tree by learning universal closures.
Only the official checker determines validity. No proof generator imports.
"""
from pathlib import Path
from array import array
from collections import Counter
import os,sys,operator,functools

def signed(u):return -(u//2) if u&1 else u//2
class Proof:
    def __init__(self,trace,path):
        self.expr=[()]
        self.keys={}
        self.size=[0]
        self.free=[0]
        self.seq=[()]
        self.parents=[()]
        self.symbols=[0]
        self.users=[0]
        self.raw=[None]
        self.read_trace(trace)
        self.read_proof(path)
        self.N=len(self.parents)
        self.fv=[0]*self.N
        self.nv=[0]*self.N
        self.branch=[0]*self.N
        self.cost=[0]*self.N
        self.repl=[0]*self.N
        self.tree=[0]*self.N
        for i in range(1,self.N):
            fv=functools.reduce(operator.or_,(self.free[abs(j)] for j in self.seq[i]),0)
            s=self.symbols[i]
            w=len(self.seq[i])
            nv=fv.bit_count()
            self.fv[i]=fv
            self.nv[i]=nv
            self.branch[i]=w-1+nv+2
            self.repl[i]=2*w-1+nv+2
            self.cost[i]=s+w+3*nv+7
            self.tree[i]=s+sum(self.tree[j] for j in self.parents[i])
        print('input',self.N-1,'lines',len(self.keys),'terms and formulas',sum(self.symbols),'symbols',self.tree[-1],'in tree',flush=True)
        assert all(self.users[1:-1])
    def add(self,key):
        if key in self.keys:return self.keys[key]
        i=len(self.expr)
        self.keys[key]=i
        self.expr.append(key)
        op=key[0]
        if op=='v':fv,s=1<<key[1],1
        elif len(key)==1:fv,s=0,1
        else:
            _,a,b=key
            x,y=self.free[abs(a)],self.free[abs(b)]
            fv=y&~x if op=='E' else x|y
            s=1+self.value(a)+self.value(b)
        self.free.append(fv)
        self.size.append(s)
        return i
    def value(self,x):return self.size[abs(x)]+int(x<0)
    def read_trace(self,path):
        raw=array('I',Path(path).read_bytes())
        it=iter(raw)
        for t in it:
            if t<128:
                x,y=next(it),next(it)
                args=() if t in (48,49) else (x,) if t==118 else (signed(x),signed(y))
                want=len(self.expr)
                idx=self.add((chr(t),*args))
                assert idx==want
            elif t==128:
                raise ValueError('Run the set slicer on the input to remove keep lists')
            elif t==129:
                i=next(it)
                assert i==len(self.seq)-1
                break
            else:
                flags=t-130
                prev=tuple(next(it) for _ in range(flags&3))
                for j in prev:self.users[j]+=1
                if flags&12:next(it)
                sequent=tuple(signed(next(it)) for _ in range(next(it)))
                self.seq.append(sequent)
                self.parents.append(prev)
                self.users.append(0)
                self.symbols.append(sum(self.value(j) for j in sequent))
    def read_proof(self,path):
        ids=[0]
        def lookup(n):return ids[n] if n>0 else -ids[-n]
        with open(path) as src:
            for row in src:
                op,*values=row.split()
                v=tuple(map(int,values))
                if op in ('0','1','v','+','*','=','<','R','|','E'):
                    k=(op,*v) if op=='v' else (op,*map(lookup,v))
                    ids.append(self.keys[k])
                elif op=='end':
                    assert v==(len(self.parents)-1,)
                else:
                    pos=len(self.raw)
                    parents=self.parents[pos]
                    assert v[:len(parents)]==parents
                    tail=v[len(parents):]
                    payload=(tail[0],*map(lookup,tail[1:])) if op=='pa' else tuple(map(lookup,tail))
                    self.raw.append((op,payload))
        assert len(self.raw)==len(self.parents)
    def select(self,ratio=10,minimum=100):
        """Mark expensive nodes used more than once, after charging earlier lemmas."""
        steps=[0]*self.N
        syms=[0]*self.N
        cuts=set()
        for i in range(1,self.N):
            steps[i]=st=1+sum(steps[x] for x in self.parents[i])
            syms[i]=tot=self.symbols[i]+sum(syms[x] for x in self.parents[i])
            n=self.users[i]
            if n>1 and st*(n-1)>minimum and tot*(n-1)>ratio*self.cost[i]*(self.repl[i]+2*n):
                cuts.add(i)
                steps[i]=self.repl[i]
                syms[i]=self.cost[i]*self.repl[i]
        return cuts
    def report(self,cuts):
        steps=[0]*self.N
        syms=[0]*self.N
        sumlen=0
        extra=0
        for i in range(1,self.N):
            st=1+sum(steps[x] for x in self.parents[i])
            tot=self.symbols[i]+sum(syms[x] for x in self.parents[i])
            if i in cuts:
                extra+=st+self.branch[i]+1
                sumlen+=tot+self.cost[i]*self.branch[i]
                st=self.repl[i]
                tot=self.cost[i]*self.repl[i]
            steps[i]=st
            syms[i]=tot
        print(len(cuts),'cuts',sum(self.cost[i] for i in cuts),'lemma sizes',steps[-1]+extra,'lines',sumlen+syms[-1],'symbol estimate excl. contexts')
def demo(P):
    for power in (1,4,16,64,256):
        c=P.select(power,16*power)
        print(power,end=' ')
        P.report(c)

class Node:
    __slots__=('kind','idx','children','parent','mark')
    def __init__(self,kind,idx,children=None):
        self.kind,self.idx,self.children=kind,idx,children if children is not None else []
        self.parent=None
        self.mark=0
        for c in self.children:c.parent=self

def postorder(root):
    path=[(root,False)]
    while path:
        item,done=path.pop()
        if done:yield item
        else:
            path.append((item,True))
            for c in reversed(item.children):path.append((c,False))

def meet(nodes):
    # The current object is a tree. A prior insertion can change depths.
    n=nodes[0]
    while n:
        n.mark=1
        n=n.parent
    for j,k in enumerate(nodes[1:],1):
        while k.mark!=j:k=k.parent
        while k:
            k.mark=j+1
            k=k.parent
    n=nodes[0]
    result=None
    while n:
        if result is None and n.mark==len(nodes):result=n
        n.mark=0
        n=n.parent
    return result

def unshare(P,cuts,local=True):
    uses={i:[] for i in cuts}
    def block(i):
        first=Node('raw',i)
        path=[first]
        while path:
            n=path.pop()
            for j in P.parents[n.idx]:
                if j in cuts:
                    c=Node('call',j)
                    uses[j].append(c)
                else:
                    c=Node('raw',j)
                    path.append(c)
                n.children.append(c)
                c.parent=n
        return first
    root=block(P.N-1)
    for i in sorted(cuts,reverse=True):
        assert len(uses[i])>1
        sub=meet(uses[i]) if local else root
        old=sub.parent
        lemma=Node('close',i,[block(i)])
        conclusion=Node('cut',i,[lemma,sub])
        if old is None:
            root=conclusion
        else:
            old.children[old.children.index(sub)]=conclusion
            conclusion.parent=old
    return root

def setup(P,cuts,scopes=None):
    plans={}
    fresh=[i for i in range(8191,0,-1) if ('v',i) not in P.keys]
    width=int(len(cuts)**.5)+1
    assert 2*width<len(fresh)
    for k,i in enumerate(sorted(cuts)):
        seq,mask=(P.seq[i],P.fv[i]) if scopes is None else scopes[i]
        gamma=sorted(seq,key=P.value,reverse=scopes is None)
        f=gamma[0]
        join=[]
        for g in gamma[1:]:
            join.append((f,g))
            f=P.add(('|',f,g))
        if scopes is None:assert P.free[abs(f)]==P.fv[i]
        assert P.free[abs(f)]&mask==mask
        remaining=P.free[abs(f)]&~mask
        quant=[]
        names=[]
        while mask:
            low=mask&-mask
            names.append(low.bit_length()-1)
            mask-=low
        if scopes is not None and len(cuts)<=len(fresh):names.append(fresh[k])
        else:names.extend([fresh[k%width],fresh[width+k//width]])
        for num in names:
            x=P.add(('v',num))
            quant.append((x,f))
            f=-P.add(('E',x,-f))
        assert P.free[abs(f)]==remaining
        plans[i]=(gamma,join,quant,f)
    return plans

def emit(P,tree,cuts,path,scopes=None):
    plans=setup(P,cuts,scopes)
    with open(path,'w') as dst:
        for x in P.expr[1:]:print(*x,file=dst)
        count=0
        def put(*args):
            nonlocal count
            print(*args,file=dst)
            count+=1
            return count
        stack=[]
        for n in postorder(tree):
            i=n.idx
            if n.kind=='raw':
                op,tail=P.raw[i]
                k=len(n.children)
                refs=stack[-k:] if k else []
                if k:del stack[-k:]
                proof=put(op,*refs,*tail)
            else:
                gamma,join,quant,f=plans[i]
                if n.kind=='call':
                    proof=put('id',gamma[0])
                    for l,r in join:proof=put('and',proof,put('id',r),-l,-r)
                    for x,g in quant:proof=put('ex',proof,x,-g,x)
                elif n.kind=='close':
                    proof=stack.pop()
                    for l,r in join:proof=put('or',proof,l,r)
                    for x,g in quant:proof=put('all',proof,x,g,x)
                else:
                    assert n.kind=='cut'
                    right=stack.pop()
                    proof=put('cut',stack.pop(),right,f)
            stack.append(proof)
        assert stack==[count]
        print('end',count,file=dst)
        print(count,'inferences in',path,flush=True)

if __name__=='__main__':
    P=Proof(sys.argv[1],sys.argv[2])
    if len(sys.argv)==3:demo(P)
    else:
        ratio,minimum=map(float,sys.argv[4:6])
        cuts=P.select(ratio,minimum)
        P.report(cuts)
        tree=unshare(P,cuts)
        emit(P,tree,cuts,sys.argv[3])
