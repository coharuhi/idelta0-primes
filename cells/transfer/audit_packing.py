"""Check the statement without loading a proof writer. Extract only the
bounded graphs from the totality clauses, and reconstruct all laws and
every hypothesis, weight function, term, and target using those graphs.
"""
from pathlib import Path
import sys
from audit import Syntax

HERE=Path(__file__).resolve().parent


class Statement(Syntax):
    def __init__(self):
        super().__init__()
        self.X,self.H,self.h,self.B,self.m=self.variables(1900,5)
        self.K,_,self.M,self.i,self.j,self.s,self.N=self.variables(4000,7)
        self.q,self.p=self.sq(self.K),self.sq(self.sq(self.H))
        self.P=self.sq(self.p)
        self.S=self.mul(self.P,self.q)
        self.limit=self.mul(self.p,self.mul(self.p,self.p))
        self.T=self.add(self.P,self.mul(self.q,self.H,self.p))

    def pair(self,f):
        assert f<0 and self.nodes[-f][0]=='|'
        return [-u for u in self.nodes[-f][1:]]

    def unpair(self,f,n):
        out=[]
        for _ in range(n-1):
            x,f=self.pair(f)
            out.append(x)
        return out+[f]

    def var(self,k):
        assert self.nodes[abs(k)][0]=='E'
        return self.nodes[abs(k)][1]

    def body(self,k):
        assert k<0 and self.nodes[-k][0]=='E'
        return -self.nodes[-k][2]

    def tail(self,k):
        assert k>0 and self.nodes[k][0]=='|'
        return self.nodes[k][2]

    def after(self,k):return self.pair(self.nodes[k][2])[1]
    def cons(self,k):return self.tail(self.body(k))

    def bit(self,f,v):
        return self.both(self.imp(f,self.eq(v,self.one)),self.imp(-f,self.eq(v,self.zero)))

    def counter(self,name,block,params,length,cap,weight,*,extra=(),region=(5000,6200)):
        text=block
        for arg in params:
            assert self.var(text)==arg
            text=self.body(text)
        a,b,c,d,e=self.unpair(text,5)
        var,body,cons,tail=self.var,self.body,self.cons,self.tail
        t,v=var(a),var(body(a))
        x,y=var(body(c)),var(cons(body(c)))
        i,z=var(e),var(d)
        j=var(tail(cons(cons(e))))
        w=var(tail(cons(tail(cons(cons(e))))))
        names=[t,v,x,y,i,z,j,w]
        assert len(set(names))==8 and all(region[0]<=self.nodes[r][1]<region[1] for r in names)
        graph=self.after(body(a))
        allowed={1900,1901,1902,1903,1904,4000,4002,4006,*[self.nodes[r][1] for r in [t,v,*params]]}
        allowed.update(self.nodes[v][1] for v in extra)
        if hasattr(self,"offset") and name=="row":allowed.add(4800)
        if name=="prediction score":allowed.add(6100)
        if name=="polynomial roots":allowed.add(6701)
        if name=="certified slices":allowed.update([6000,6001,6300,6301,self.nodes[self.codes][1]])
        assert self.bounded[abs(graph)] and self.free[abs(graph)]<=allowed
        def call(s,r,*args):
            assert len(args)==len(params)
            return self.change(graph,dict(zip([t,v,*params],[s,r,*args])))
        def value(s,r):return call(s,r,*params)
        forall,each,some,imp=self.all,self.every,self.some,self.imp
        eq,le,B=self.eq,self.le,self.B
        p0=forall(t,some(v,B,graph))
        p1=forall(t,each(x,B,imp(value(t,x),le(x,self.mul(length,cap)))))
        p2=forall(t,each(x,B,each(y,B,imp(value(t,x),imp(value(t,y),eq(x,y))))))
        p3=each(z,B,imp(value(self.zero,z),eq(z,self.zero)))
        step=imp(value(self.inc(i),z),each(j,B,imp(value(i,j),each(w,B,imp(weight(i,w),eq(z,self.add(j,w)))))))
        p4=each(i,length,each(z,B,step))
        assert text==self.conj(p0,p1,p2,p3,p4),name
        print(name,'bounded total, bounded output, unique, base and step confirmed')
        return call

    def reward(self,a,v):
        f=self.lt(a,self.K)
        return self.both(self.imp(f,self.eq(self.add(v,self.sq(a)),self.double(self.mul(self.K,a)))),
                         self.imp(-f,self.eq(v,self.q)))

    def scores(self,blocks):
        row=self.counter('row',blocks[0],[self.s],self.M,self.one,lambda x,v:self.bit(self.rel(self.s,x),v))
        a,=self.variables(4130,1)
        def weight(s,j,v):return self.some(a,self.B,self.both(row(j,a,s),self.reward(a,v)))
        parent=self.counter('parent',blocks[1],[self.i],self.S,self.q,lambda u,v:weight(u,self.i,v))
        child=self.counter('children',blocks[2],[],self.q,self.q,lambda u,v:weight(self.add(self.S,u),self.M,v))
        return row,parent,child

    def shift(self,r):return r
    def edge(self,s,j):return self.rel(self.shift(s),j)
    def parameters(self):return [self.K,self.M,self.N]

    def requirements(self):
        each,some,eq,imp,both,rel=self.every,self.some,self.eq,self.imp,self.both,self.edge
        add,mul=self.add,self.mul
        M,N,q,S=self.M,self.N,self.q,self.S
        j,r,t=self.variables(4410,3)
        owner=lambda a:rel(add(S,a),j)
        own=each(j,M,some(r,q,both(owner(r),each(t,q,imp(owner(t),eq(t,r))))))
        j,b,r,t=self.variables(4500,4)
        hit=lambda a:rel(add(mul(b,q),a),j)
        freq=each(j,M,each(b,self.P,some(r,q,both(hit(r),each(t,q,imp(hit(t),eq(t,r)))))))
        i,j,t=self.variables(4630,3)
        a,u,s=self.variables(4600,3)
        def labels(offset,n,length,test):
            row=lambda x:self.rel(add(offset,x),u)
            fresh=both(row(s),-some(a,s,row(a)))
            return each(s,length,imp(test(s),some(u,n,fresh)))
        base=lambda x:self.shift(add(S,q,mul(x,M)))
        slots=each(t,q,labels(base(t),self.K,M,lambda x:rel(add(S,t),x)))
        off=add(base(q),mul(add(mul(i,M),j),S))
        sep=each(j,M,each(i,j,labels(off,N,S,lambda x:both(rel(x,i),rel(x,j)))))
        return [own,freq,slots,sep]

    def claim(self,part):
        a,b,c,rest=self.unpair(part,4)
        _,parent,child=self.scores([a,b,c])
        v,w=self.variables(4450,2)
        def read(x,f,y):return self.every(x,self.B,self.imp(f,y))
        rhs=self.add(w,self.double(self.mul(self.P,self.q,self.K)))
        le=self.le(self.mul(self.P,v),rhs)
        prop=read(v,child(self.q,v),read(w,parent(self.S,w,self.M),le))
        assert rest==self.close([],self.requirements(),prop),'transfer mismatch'

    def inputs(self):
        return [self.lt(self.zero,self.K),self.le(self.K,self.H),self.le(self.M,self.limit),
                self.le(self.N,self.limit),self.le(self.mul(self.q,self.N),self.T)]

    def check(self,path):
        goal=self.read(path)
        root=self.body(self.body(goal))
        log=-self.nodes[self.tail(root)][1]
        self.log(self.read(HERE.parent/'Two-ranks/proofs/log_total_full.goal'),log)
        f=self.tail(self.tail(self.tail(root)))
        for _ in range(3):f=self.after(f)
        _,each=self.pair(f)
        part=each
        for _ in self.parameters():part=self.body(part)
        for _ in self.inputs():part=self.tail(part)
        self.claim(part)
        all_cases=self.close(self.parameters(),self.inputs(),part)
        low=self.one
        for _ in range(32):low=self.mul(low,self.double(self.one))
        for _ in range(3):low=self.sq(low)
        out=self.both(self.lt(self.one,self.B),all_cases)
        for v,b in [(self.m,self.inc(self.B)),(self.B,self.X),(self.h,self.H)]:out=self.some(v,b,out)
        assert goal==self.close([self.X,self.H],[self.lt(self.zero,self.X),log,self.le(low,self.H)],out)
        print('Exact floor log, size restrictions, incidence and label hypotheses, and conclusion confirmed')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions')
    Statement().check(sys.argv[1])
