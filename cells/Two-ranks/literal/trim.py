"""Untrusted local proof-tree optimization before literal export.
Commute a cut down one unbranched path, then omit an identity.
The result, including every rearranged context, goes to the same checker.
"""
from functools import lru_cache
import sys


def trim(P):
    assert set(P.users[1:-1])=={1} and P.users[-1]==0
    @lru_cache(None)
    def sub(i,x,z):
        if i==x:return z
        if not (P.free[abs(i)]&P.free[x]):return i
        op,u,v=P.expr[abs(i)]
        return (1 if i>0 else -1)*P.keys[op,sub(u,x,z),sub(v,x,z)]
    def shape(op,args):
        if op=='cut':return (args[0],-args[0]),None
        if op=='or':return args,P.keys['|',*args]
        if op=='and':
            x,y=args
            return args,-P.keys['|',-x,-y]
        assert op in ('all','ex')
        x,b,z=args
        sign=1 if op=='ex' else -1
        return (sub(b,x,z),),sign*P.keys['E',x,sign*b]
    # The figures used to choose rewrites are estimates only.
    @lru_cache(None)
    def id_cost(i):
        op,*args=P.expr[i]
        st=2*P.size[i]+1
        if op=='|':
            return 7*st+sum(id_cost(abs(u)) for u in args)
        if op=='E':return 3*st+id_cost(abs(args[1]))
        return 2*st
    class Item:
        __slots__=('cmd','seq','ps','cost')
        def __init__(self,cmd,seq,ps):
            self.cmd,self.seq,self.ps=cmd,frozenset(seq),ps
            self.cost=sum(map(P.value,seq))
            if cmd[0]=='id':self.cost=id_cost(abs(cmd[1][0]))
            if cmd[0]=='and':self.cost*=1+len(ps[0].seq^ps[1].seq)
            if cmd[0]=='cut':self.cost*=1+len(ps[0].seq&ps[1].seq)
    def join(cmd,ps):
        op,args=cmd
        take,give=shape(op,args)
        result=set()
        if op=='or':
            result=set(ps[0].seq)
            if result.isdisjoint(take):return
            result.difference_update(take)
        else:
            for node,x in zip(ps,take):
                if x not in node.seq:return
                result.update(node.seq-{x})
        if op=='all' and any(P.free[abs(x)]&P.free[args[2]] for x in result):return
        if give is not None:result.add(give)
        return Item(cmd,result,ps)
    def push(n,side):
        u,v=n.ps[side],n.ps[1-side]
        a=n.cmd[1][0]*(-1 if side else 1)
        path=[]
        gain=n.cost
        while u.ps:
            if len(path)>128:return
            op,args=u.cmd
            take,give=shape(op,args)
            if a==give:return
            where=[k for k,p in enumerate(u.ps) if a in p.seq and
                   (a not in take if op=='or' else a!=take[k])]
            if len(where)!=1:return
            k=where[0]
            path.append((u,k))
            gain+=u.cost
            u=u.ps[k]
        if u.cmd[0]!='id':return
        gain+=u.cost
        for parent,k in reversed(path):
            ps=list(parent.ps)
            ps[k]=v
            v=join(parent.cmd,tuple(ps))
            if not v:return
            gain-=v.cost
        if gain>0 and v.seq==n.seq:return gain,v
    nodes=[None]
    improvements=0
    for i in range(1,P.N):
        op,args=P.raw[i]
        ps=tuple(nodes[k] for k in P.parents[i])
        n=Item((op,args),P.seq[i],ps)
        if op=='cut':
            choices=[z for z in (push(n,0),push(n,1)) if z]
            if choices:
                n=max(choices,key=lambda p:p[0])[1]
                improvements+=1
        nodes.append(n)
    root=nodes[-1]
    P.parents=[()];P.seq=[()];P.symbols=[0];P.raw=[None]
    todo=[(root,False)]
    ids={}
    while todo:
        n,done=todo.pop()
        if not done:
            todo.append((n,True))
            todo.extend((u,False) for u in reversed(n.ps))
            continue
        assert n not in ids
        ids[n]=len(P.parents)
        P.parents.append(tuple(ids[u] for u in n.ps))
        P.seq.append(tuple(sorted(n.seq)))
        P.symbols.append(sum(map(P.value,n.seq)))
        P.raw.append(n.cmd)
    P.N=len(P.parents)
    P.users=[0]+[1]*(P.N-2)+[0]
    print('trim',improvements,'identities saved,',P.N-1,'lines,',
          sum(P.symbols),'sequent symbols',file=sys.stderr)
    return improvements


def run(P):
    sys.setrecursionlimit(100000)
    for rep in range(6):
        if trim(P)==0:break
