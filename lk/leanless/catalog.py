"""Simultaneous abstraction for actual weights. The test pass replays all instances."""
import pickle
from pathlib import Path
from functools import cache
from collections import defaultdict, Counter


class Catalog:
    factor_terms=False
    def __init__(self,path,inner=None):
        with path.open('rb') as src:self.used,self.calls,self.graphs,self.dag=pickle.load(src)
        self.free={}
        for i in sorted(self.dag):
            op,args=self.dag[i]
            if op=='v':bits=1<<args[0]
            elif op=='S':
                tag,vals=inner['entries'][tuple(args[-3:])]
                self.dag[i]=('S',(tag,*args[:7],*vals))
                bits=0
                for a in self.dag[i][1][1:]:bits|=self.free[a]
            elif not args:bits=0
            else:
                x,y=[self.free[abs(i)] for i in args]
                bits=y&~x if op=='E' else x|y
            self.free[i]=bits
        self.signatures={}
        self.groups=defaultdict(set)
        self.programs=[]
        self.entries={}
        for _,xs in self.calls+self.graphs:
            i,r,f=xs[-3:]
            k=i,r,self.shape(f,self.free[i]|self.free[r])
            self.groups[k].add(f)
        for (i,r,shape),forms in self.groups.items():
            terms=sorted(forms)
            tag=len(self.programs)
            obj,columns=self.columns(i,r,terms)
            self.programs.append((i,r,obj,len(columns)))
            for n,f in enumerate(terms):
                self.entries[i,r,f]=(tag,tuple(col[n] for col in columns))

    @cache
    def shape(self,j,bound):
        if j<0:return -self.shape(-j,bound)
        op,xs=self.dag[j]
        bound &= self.free[j]
        if op in ('0','1','v','+','*') and not bound:return 1
        if op=='v':raw=(op,xs[0])
        elif op=='S':raw=(op,xs[0],*(self.shape(t,bound) for t in xs[1:]))
        else:
            x,y=xs
            if op=='E':raw=op,x,self.shape(y,bound|self.free[x])
            else:raw=op,self.shape(x,bound),self.shape(y,bound)
        return self.signatures.setdefault(raw,2+len(self.signatures))

    def columns(self,i,r,terms):
        slots={}
        @cache
        def go(fs,bound):
            return intern(fs,bound&self.free[abs(fs[0])])
        @cache
        def intern(fs,bound):
            if fs[0]<0:return ('neg',go(tuple(-f for f in fs),bound))
            op,args=self.dag[fs[0]]
            if op in ('0','1','v','+','*') and not (self.free[fs[0]] & bound):
                if not self.free[fs[0]] and len(set(fs))==1:return ('fixed',fs[0])
                # An operator shared by the entire column can stay in the
                # template. Stop as soon as the operators cease to agree.
                if (not self.factor_terms or op not in ('+','*') or
                     any(self.dag[f][0]!=op for f in fs)):
                    return ('slot',slots.setdefault(fs,len(slots)))
            if op=='v':return ('v',fs[0])
            aa=[self.dag[f][1] for f in fs]
            if op=='S':
                assert all(a[0]==args[0] and len(a)==len(args) for a in aa)
                return (op,args[0],*(go(tuple(a[k] for a in aa),bound) for k in range(1,len(args))))
            if op=='E':return ('E',args[0],go(tuple(a[1] for a in aa),bound|self.free[args[0]]))
            return (op,go(tuple(a[0] for a in aa),bound),go(tuple(a[1] for a in aa),bound))
        x=go(tuple(terms),self.free[i]|self.free[r])
        go.cache_clear()
        intern.cache_clear()
        return x,list(slots)

    def verify(self):
        num=0
        for (i,r,f),(tag,vals) in self.entries.items():
            p,q,expr,sz=self.programs[tag]
            assert (i,r,len(vals))==(p,q,sz)
            seen=set()
            def check(j,e):
                k=(j,id(e))
                if k in seen:return
                seen.add(k)
                if e[0]=='neg':
                    assert j<0
                    return check(-j,e[1])
                if e[0] in ('v','fixed'):
                    assert j==e[1]
                    return
                if e[0]=='slot':
                    assert j==vals[e[1]]
                    return
                op,args=self.dag[j]
                assert op==e[0]
                if op=='S':
                    assert args[0]==e[1] and len(args)==len(e)-1
                    for a,t in zip(args[1:],e[2:]):check(a,t)
                    return
                if op=='E':assert args[0]==e[1]
                else:check(args[0],e[1])
                check(args[1],e[2])
            check(f,expr)
            num+=1
        print('exact reconstructions',num,flush=True)
        print('tags',len(self.programs),'slots',max(e[-1] for e in self.programs),flush=True)
        print('slot distribution',Counter(e[-1] for e in self.programs),flush=True)


if __name__=='__main__':
    import sys
    d=int(sys.argv[1]) if len(sys.argv)>1 else 1
    assert d in (1,2)
    suffix=str(d) if d==2 else ''
    inner=None
    if suffix:
        with open('certs/large/catalog.pkl','rb') as src:inner=pickle.load(src)
    C=Catalog(Path('certs/large/leaf'+suffix+'.pkl'),inner)
    C.verify()
    C.signatures.clear()
    C.groups.clear()
    with open("certs/large/catalog"+suffix+".pkl","wb") as out:pickle.dump(C.__dict__,out)
