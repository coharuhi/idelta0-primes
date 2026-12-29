"""Audit the outer statements of all three short counters.

The graph itself is extracted from the existential clause. Verify its
boundedness and all occurrences at zero, t, t+1 and values v,x,y,p,q.
Match the log template with the project's log-totality target up to an
injective change of numerical variable names. No proof writer imports.
"""
from pathlib import Path
import sys


class Audit:
    def __init__(self):
        self.nodes=[None]
        self.ids={}
        self.free=[set()]
        self.bounded=[False]

    def mk(self,op,*args):
        row=(op,*args)
        if row in self.ids:return self.ids[row]
        n=len(self.nodes)
        self.ids[row]=n
        self.nodes.append(row)
        args0=[abs(i) for i in args]
        ok=True
        if op=='v':fv={args[0]}
        elif op=='E':
            x,f=args
            fv=self.free[abs(f)]-self.free[x]
            body=self.nodes[abs(f)]
            ok=f<0 and body[0]=='|' and body[1]<0
            if ok:
                _,m,r=body
                L=self.nodes[-m]
                ok=L[:2]==('<',x) and not (self.free[x]&self.free[L[2]]) and self.bounded[abs(r)]
        else:
            fv=set().union(*(self.free[i] for i in args0))
            ok=all(self.bounded[i] for i in args0)
        self.free.append(fv)
        self.bounded.append(ok)
        return n

    def read(self,path):
        ids=[None]
        lines=Path(path).read_text('ascii').splitlines()
        def get(i):
            assert 0<abs(i)<len(ids)
            return ids[i] if i>0 else -ids[-i]
        for line in lines[:-1]:
            op,*tail=line.split()
            args=list(map(int,tail))
            ids.append(self.mk(op,*(args if op=='v' else map(get,args))))
        op,n=lines[-1].split()
        assert op=='goal'
        f=get(int(n))
        assert not self.free[abs(f)]
        return f

    def change(self,f,d):
        # The two original place holders are never bound inside the graph.
        # The new terms have no variable in common with any inner binder.
        rows={0:0}
        live={abs(f)}
        for j in range(abs(f),0,-1):
            if j in live and self.nodes[j][0]!='v':
                live.update(abs(z) for z in self.nodes[j][1:])
        for j in sorted(live):
            tag,*a=self.nodes[j]
            if tag=='v':
                rows[j]=d.get(j,j)
            elif tag=='E':
                assert a[0] not in d and all(self.free[a[0]].isdisjoint(self.free[x]) for x in d.values())
                rows[j]=self.mk(tag,a[0],rows[a[1]])
            else:rows[j]=self.mk(tag,*(rows[x] for x in a))
            rows[-j]=-rows[j]
        return rows[f]

    def log(self,ref,candidate):
        # The first existence conjunct of the given log-totality goal.
        imp=-self.nodes[-ref][2]
        some=self.nodes[imp][2]
        data=-self.nodes[-self.nodes[some][2]][2]
        pat=-self.nodes[-data][1]
        assert self.free[abs(pat)]=={1310,1311}
        assert self.bounded[abs(candidate)] and self.free[abs(candidate)]=={1900,1901}
        rename={1310:1900,1311:1901}
        todo=[(pat,candidate)]
        seen=set()
        while todo:
            x,y=todo.pop()
            if (x,y) in seen:continue
            seen.add((x,y))
            assert (x<0)==(y<0)
            op,*a=self.nodes[abs(x)]
            op2,*b=self.nodes[abs(y)]
            assert op==op2
            if op=='v':assert rename.setdefault(a[0],b[0])==b[0]
            else:todo.extend(zip(a,b))
        assert len(set(rename.values()))==len(rename)

    def verify(self,logpath,goalpath,indicator,paddedpath=None,short=False):
        mk=self.mk
        V=lambda i:mk('v',i)
        zero,one=mk('0'),mk('1')
        add=lambda x,y:mk('+',x,y)
        inc=lambda x:add(x,one)
        mul=lambda x,y:mk('*',x,y)
        lt=lambda x,y:mk('<',x,y)
        le=lambda x,y:-lt(y,x)
        eq=lambda x,y:mk('=',x,y)
        rel=lambda x,y:mk('R',x,y)
        both=lambda x,y:-mk('|',-x,-y)
        imp=lambda x,y:mk('|',-x,y)
        ex=lambda x,f:mk('E',x,f)
        all0=lambda x,f:-ex(x,-f)
        some=lambda x,n,f:ex(x,both(lt(x,n),f))
        every=lambda x,n,f:all0(x,imp(lt(x,n),f))
        def wrap(fn,seq,f):
            for v in reversed(seq):f=fn(v,f)
            return f
        def conj(*xs):return wrap(both,xs[:-1],xs[-1])
        def ith(f,k,sign=-1):
            for _ in range(k):
                f=sign*self.nodes[abs(f)][2]
            return f
        def repeat(fn,x,n):
            for _ in range(n):x=fn(x,x)
            return x
        def length(x):
            if not short:return repeat(mul,x,8)
            y=repeat(mul,x,6)
            return mul(y,mul(y,y))
        power=192 if short else 256
        root=self.read(goalpath)
        X,H,u,B,b,N,K=map(V,range(1900,1907))
        a=V(1930)
        t,v,x,y=map(V,[1550,1560,1570,1571])
        i,c,d,w=map(V,[531,2600,2601,2602])
        r=inc(u)
        M=mul(r,add(mul(r,r),mul(r,r)))
        h=add(add(M,mul(r,inc(r))),inc(inc(add(M,M))))
        statement=ith(root,3)
        premise=ith(statement,1,1)
        log=-self.nodes[premise][1]
        self.log(self.read(logpath),log)
        digit=one
        for _ in range(32 if short else 64):digit=mul(digit,add(one,one))
        size=repeat(mul,digit,3)
        args=[X,H,a if indicator else K]
        cond=[lt(zero,X),log,le(size,H)]
        if indicator:
            K=one
            def weight(t,v):return both(imp(rel(t,a),eq(v,one)),imp(-rel(t,a),eq(v,zero)))
        else:
            weight=rel
            cond+=[le(K,repeat(mul,H,9)),all0(t,ex(v,rel(t,v))),
                   wrap(all0,[t,x],imp(rel(t,x),le(x,K))),
                   wrap(all0,[t,x,y],imp(rel(t,x),imp(rel(t,y),eq(x,y))))]
        out=ith(statement,len(cond),1)
        for _ in range(3):out=ith(out,2)
        sums=ith(out,2)
        facts=ith(ith(sums,1),1,1)
        total=-self.nodes[-facts][1]
        graph=ith(ith(total,1),2)
        assert self.bounded[abs(graph)]
        symbols=[0]
        depth=[0]
        calls=[0]
        for tag,*xs in self.nodes[1:]:
            if tag=='v':xs=[]
            symbols.append(1+sum(symbols[abs(x)]+int(x<0) for x in xs))
            depth.append(int(tag=='E')+max([depth[abs(x)] for x in xs] or [0]))
            calls.append(int(tag=='R')+sum(calls[abs(x)] for x in xs))
        print(Path(goalpath).name,'graph',symbols[abs(graph)]+int(graph<0),'symbols',
              depth[abs(graph)],'depth',calls[abs(graph)],'occurrences of R')
        expected={1900,1902,1903,1904,1905,1550,1560}
        if indicator:expected.add(1930)
        assert self.free[abs(graph)]==expected,self.free[abs(graph)]
        def S(s,z):return self.change(graph,{t:s,v:z})
        def read(j,f,z):return every(j,B,imp(f,z))
        exist=all0(t,some(v,B,graph))
        bounded=all0(t,read(x,S(t,x),le(x,mul(N,K))))
        single=all0(t,every(x,B,every(y,B,imp(S(t,x),imp(S(t,y),eq(x,y))))))
        base=read(c,S(zero,c),eq(c,zero))
        move=every(i,N,read(c,S(inc(i),c),read(d,S(i,d),read(w,weight(i,w),eq(c,add(d,w))))))
        conclusion=all0(N,imp(le(N,length(H)),conj(exist,bounded,single,base,move)))
        wanted=some(u,H,some(B,X,some(b,inc(B),conj(le(h,H),lt(K,B),conclusion))))
        assert root==wrap(all0,args,wrap(imp,cond,wanted))
        print(Path(goalpath).name,f'bounded prefix graph verified at every occurrence, length H^{power}')

        if paddedpath:
            assert indicator
            n,A,j,h0,u0,b0,m0,N0=map(V,range(1970,1978))
            sample=self.read(paddedpath)
            Y=V(1978) if short else repeat(mul,add(inc(n),inc(n)),512)
            sub={X:Y,H:h0,a:A,u:u0,B:b0,b:m0,N:N0}
            read_j=self.change(log,{X:inc(n),H:j})
            read_h=self.change(log,{X:Y,H:h0})
            cap=le(self.change(h,{u:u0}),h0)
            prefix=self.change(facts,sub)
            bound0=le(N0,length(inc(j)))
            final=conj(read_j,read_h,cap,lt(one,b0),all0(N0,imp(bound0,prefix)))
            for xi,limit in reversed([(j,inc(n)),(h0,Y),(u0,h0),(b0,Y),(m0,inc(b0))]):
                final=some(xi,limit,final)
            section=all0(A,final)
            assert sample==all0(n,ex(Y,section) if short else section)
            print(Path(paddedpath).name,f'no hypotheses, length (1 + floor(log2(n+1)))^{power}')

if __name__=='__main__':
    if not __debug__:sys.exit('run with assertions enabled')
    short=sys.argv[1:2]==["--short"]
    log,weighted,count,padded=sys.argv[2 if short else 1:]
    Audit().verify(log,weighted,False,short=short)
    Audit().verify(log,count,True,padded,short)
