#!/usr/bin/env python3
"""Measure a different induction for a missed prefix edit.
Only syntax and small examples are tested. This is NOT a proof script.
Reads the exact graph from proofs/decoded/statement.goal if --source is
omitted. See notes/path.md for the mathematical argument.
"""
import argparse
from pathlib import Path
import sys
from itertools import product
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'cells'))
from words import *
import arith

# Use disjoint variables for new parameters and for all new binders.
arith.level=7200
N,L,b=V(5035),V(401),V(508)
addr,out=V(7000),V(7001)
M,src,path,ans,old,edit,new=map(V,range(7010,7017))


def extract(file):
    d={}
    for line in file.read_text('ascii').splitlines():
        op,*fields=line.split()
        a=list(map(int,fields))
        if op=='goal':
            g=d[a[0]]
            break
        val=mk(op,*(a if op=='v' else [d[j] for j in a]))
        idx=len(d)//2+1
        d[idx],d[-idx]=val,-val
    after=lambda u:nodes[u][2]
    first=lambda u:-nodes[-u][1]
    last=lambda u:-nodes[-u][2]
    # The moving-digit graph takes its tape height from K. It omits
    # parameter 5025, leaving one fewer universal quantifier.
    params=[]
    while g<0 and nodes[-g][0]=='E':
        params.append(nodes[-g][1])
        g=last(g)
    original=[V(5000+i) for i in (1,2,3,4,5,6,8,9,11,12,15,16,19,21,24,25,26,27)]
    moving=[p for p in original if p!=V(5025)]
    assert params in (original+[N,L,b],moving+[N,L,b])
    facts=[]
    for _ in range(6):
        facts.append(-nodes[g][1])
        g=after(g)
    logarithm=facts[4]
    assert set(vars_of(logarithm))=={5035,508}
    miss=last(after(g))
    step=last(last(after(miss)))
    forbidden=last(after(step))
    atomic=first(last(after(-forbidden)))
    # D(z,k,u) in the forbidden replacement, with address k*N+z.
    z,k,u=V(406),V(403),V(404)
    a=add(mul(k,N),z)
    assert set(vars_of(atomic)) & {402,403,404,406}=={403,404,406}
    remap={}
    for j in reachable([atomic]):
        op,*args=nodes[j]
        if j==a:f=addr
        elif j==u:f=out
        else:f=mk(op,*(args if op=='v' else [remap[e] for e in args]))
        remap[j],remap[-j]=f,-f
    graph=remap[atomic]
    assert change(change(graph,addr,a),out,u)==atomic
    assert set(vars_of(graph)) & {403,404,406,7000,7001}=={7000,7001}
    read=first(last(graph))
    assert uses[abs(read)]==1 and uses[abs(graph)]==3
    return logarithm,graph,read


def logarithm_of(x,h):
    return change(change(logarithm,N,x),b,h)


def entry(a,y):
    return change(change(decoder,addr,a),out,y)


def run(m,u,x,y,upper):
    # The bit at place k is the bit for the step from 2k to k.
    # Record slots are numbered in the reverse of traversal order.
    def record(c):
        def step(k):
            def values(a,f,s):
                def requests(h):
                    # Three requests, indexed by state, slot and answer.
                    # At the upper level use T(L,state,index,answer).
                    def lifted(state,index,answer):
                        when=Or(And(eq(state,c),eq(index,h),eq(answer,f)),
                                And(eq(state,c),eq(index,plus(h)),eq(answer,a)),
                                And(eq(state,a),eq(index,s),eq(answer,f)))
                        return imp(when,run(L,state,index,answer,False))
                    return both(logarithm_of(k,h),all0([N,L,N],lifted))
                def direct(address,answer):
                    when=Or(both(eq(address,add(mul(k,N),c)),eq(answer,f)),
                            both(eq(address,add(mul(tw(k),N),c)),eq(answer,a)),
                            both(eq(address,add(mul(plus(s),N),a)),eq(answer,f)))
                    return imp(when,entry(address,answer))
                checks=ex(L,requests) if upper else all0([mul(plus(L),N),N],direct)
                return And(digit(x,k,two,s),imp(eq(k,O),eq(f,y)),
                           imp(eq(tw(k),m),eq(a,u)),checks)
            return imp(dy(k),ex([N,N,two],values))
        return all0(m,step)
    return both(imp(eq(m,O),eq(u,y)),ex(N,record))


def represent(m,upper):
    limit=N if upper else L
    def output(u,x,y):
        if upper:
            return both(run(m,u,x,y,True),-run(N,x,x,y,True))
        keep=all0(N,lambda z:imp(run(L,old,x,z,False),eq(y,z)))
        return And(run(m,u,x,y,False),imp(eq(x,edit),eq(y,new)),
                   imp(lt(x,edit),keep))
    def block(h):
        def require(u,x):
            test=both(le(mul(m,h),x),lt(x,mul(m,plus(h))))
            return imp(test,ex(N,lambda y:output(u,x,y)))
        return ex(N,lambda u:all0(limit,lambda x:require(u,x)))
    return imp(both(dy(m),le(m,limit)),all0(limit,block))


def completed(raw):
    # The bitwise union of all answers to this one question.
    # This agrees with a defined guarded entry, whose raw answer exists
    # and is unique. If there are no answers the result is 0.
    def place(k):
        def yes(y):return digit(y,k,two,O)
        return imp(dy(k),iff(yes(out),
                  ex(N,lambda z:both(change(raw,out,z),yes(z)))))
    with fresh(200):return all0(N,place)


def joint(m,upper):
    limit=N if upper else L
    def output(u,x,v,w):
        def query(d,s,t):
            both_calls=either(And(eq(d,m),eq(s,u),eq(t,v)),
                              And(eq(d,limit),eq(s,x if upper else old),eq(t,w)))
            return imp(both_calls,run(d,s,x,t,upper))
        # One call to the path test covers the two evaluations.
        verdict=-eq(v,w) if upper else both(imp(eq(x,edit),eq(v,new)),
                                           imp(lt(x,edit),eq(v,w)))
        return imp(all0([plus(limit),N,N],query),verdict)
    def block(h):
        def require(u,x):
            test=both(le(mul(m,h),x),lt(x,mul(m,plus(h))))
            return imp(test,all0([N,N],lambda v,w:output(u,x,v,w)))
        return ex(N,lambda u:all0(limit,lambda x:require(u,x)))
    return imp(both(dy(m),le(m,limit)),all0(limit,block))


def induction(predicate,upper):
    # The extra quantifier makes this an ordinary successor induction.
    # For dyadic s+1>1, double (s+1)/2, which is already covered.
    return all0(plus(N if upper else L),lambda m:imp(le(m,M),predicate(m,upper)))


def range_exponents(f):
    # For Y >= 2 exceeding the free parameters other than the cutoff,
    # estimate every guard of the formula. Exponents are relative
    # to Y. Use this estimate only on the ungrouped matrix.
    def lim(k,env):
        op,*args=nodes[k]
        if op in ('0','1'):return 0
        if op=='v':
            assert k!=M
            return env.get(k,1)
        a,b=[lim(x,env) for x in args]
        assert op in ('+','*')
        return a+b if op=='*' else max(a,b)+1
    def walk(k,env):
        op,x,y=nodes[abs(k)]
        if op=='|':return max(walk(x,env),walk(y,env))
        if op!='E':return 0
        _,guard,body=nodes[-y]
        assert nodes[-guard][:2]==('<',x)
        assert x not in env,(nodes[x],sorted(nodes[v][1] for v in env))
        cap=lim(nodes[-guard][2],env)
        return max(cap,walk(body,{**env,x:cap}))
    return walk(f,{})


def packed(f,level):
    # Use new variables 4,35,...,50 as radix root and precomputed powers.
    # The decoder above uses the version with 5000 added to its indices.
    import low
    assert all(v not in vars_of(f) for v in [4,*range(35,51)])
    tmp=arith.level
    arith.level=0
    try:
        g=low.shallow(f,level,16,True)
    finally:
        arith.level=tmp
    assert set(vars_of(g))-set(vars_of(f))<={4,*range(35,51)}
    return g


def check_instance(f,checker):
    """Emit the induction axiom for this matrix and close its parameters.
    These steps check admissibility only. No base or successor is claimed.
    """
    import struct, tempfile, subprocess
    from functools import lru_cache
    @lru_cache(None)
    def word(t):
        if t<0:return b'!\x00'+word(-t)
        op,*args=nodes[t]
        if op=='v':return struct.pack('<H',args[0]+256)
        return struct.pack('<H',ord(op))+b''.join(word(z) for z in args)
    def framed(t):
        a=word(t)
        assert len(a)==2*(length[abs(t)]+int(t<0))
        return struct.pack('<I',len(a)//2)+a
    def line(op,args,w):
        return op.encode('ascii')+b'\0'+b''.join(map(framed,args))+b'\x01\0'+framed(w)
    base=change(f,M,Z)
    step=Forall(M,imp(f,change(f,M,plus(M))))
    sentence=imp(base,imp(step,Forall(M,f)))
    with tempfile.TemporaryDirectory() as work:
        goal=Path(work)/'goal'
        proof=Path(work)/'proof'
        with proof.open('wb') as fp:
            fp.write(line('d',[M,f],sentence))
            for v in vars_of(sentence):
                a=V(v)
                old=sentence
                sentence=Forall(a,old)
                fp.write(line('u',[a,old,a],sentence))
            assert not vars_of(sentence)
            fp.write(b'\0\0')
        goal.write_bytes(framed(sentence))
        with proof.open('rb') as fp:
            r=subprocess.run([checker,goal],stdin=fp,capture_output=True,check=False)
            assert r.returncode==0 and b'OK STRICT LITERAL' in r.stdout and b'1 inductions' in r.stdout,(r.stdout,r.stderr)
    word.cache_clear()


def partial_rows():
    # Raw sets of answers on each slot for 2, 4 and 8 states.
    # A missing answer becomes 0. Singletons are unchanged.
    for n in (2,4,8):
        for choices in range(1<<n):
            answers=[x for x in range(n) if (choices>>x)&1]
            word=sum(d for d in (1,2,4) if d<n and any(x&d for x in answers))
            assert word<n
            if len(answers)<=1:assert word==(answers or [0])[0]
    # Check the three-request condition allowing repeated keys.
    domain=list(product(range(2),repeat=2))
    for mask in range(16):
        for a,b,c in product(domain,repeat=3):
            use=[a,b,c]
            graph={x for i,x in enumerate(domain) if mask>>i&1}
            assert all(x in graph for x in use)==all(x not in use or x in graph for x in domain)
    print('Set-of-answers and joint-request tests passed.')

def stats(source,save,checker):
    global logarithm,decoder
    logarithm,real,raw=extract(source)
    if save:save.mkdir(exist_ok=False)
    print('graph\tpredicate\ttokens\tdepth\tR')
    def report(scenario,name,f,copies):
        assert bounded[abs(f)]
        assert uses[abs(f)]==copies*uses[abs(decoder)]
        assert set(vars_of(f)) & set(range(7200,8192))==set()
        print(scenario,name,length[abs(f)]+int(f<0),rank[abs(f)],uses[abs(f)],sep='\t')
        if checker and scenario=='decoded-total' and name.startswith(('diagonal','edit')):
            check_instance(f,checker)
        if save:write_goal(f,save/(scenario+'-'+name+'.formula'))
    for scenario,decoder in [('free',R(addr,out)),('decoded',real)]:
        for name,f in [('entry',decoder),('lower',run(M,src,path,ans,False)),
                       ('upper',run(M,src,path,ans,True)),
                       ('edit',represent(M,False)),('diagonal',represent(M,True))]:
            report(scenario,name,f,2 if name in ('edit','diagonal') else 1)
    for scenario,decoder in [('free-total',completed(R(addr,out))),('decoded-total',completed(raw))]:
        for name,f in [('entry',decoder),('lower',run(M,src,path,ans,False)),
                       ('upper',run(M,src,path,ans,True)),
                       ('edit',induction(joint,False)),('diagonal',induction(joint,True))]:
            report(scenario,name,f,1)
            if name in ('edit','diagonal'):
                e=range_exponents(f)
                assert e<=128,e
                if scenario=='decoded-total':
                    for level in (40,50,60):
                        report(scenario,name+'-'+str(level),packed(f,level),1)


def finite():
    # Exhaust partial binary transition tables for n=2 and n=3.
    # The short storage model uses every partial 3-slot record. This
    # separates the local equations from the impossible edit hypothesis.
    total=0
    for n in (2,3):
        for flat in product(range(-1,n),repeat=2*n):
            def transition(a,s):return flat[2*a+s]
            for m in (1,2,4):
                length=m.bit_length()-1
                paths=set()
                for tape in product(range(-1,n),repeat=length+1):
                    if -1 in tape:continue
                    for x in range(m):
                        if all(transition(tape[i+1],(x>>i)&1)==tape[i]
                               for i in range(length)):
                            paths.add((tape[-1],x,tape[0]))
                forward=set()
                for u,x in product(range(n),range(m)):
                    a=u
                    for i in reversed(range(length)):
                        a=transition(a,(x>>i)&1)
                        if a==-1:break
                    if a!=-1:forward.add((u,x,a))
                assert paths==forward
                total+=1
    print(total,'comparisons of reversed records with forward evaluation passed.')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--source',type=Path,default=root/'proofs/decoded/statement.goal')
    a.add_argument('--save',type=Path)
    a.add_argument('--test',action='store_true')
    a.add_argument('--checker',type=Path,help='Optional compiled strict flatcheck. Check only syntactic admissibility of eight matrices.')
    args=a.parse_args()
    if not __debug__:sys.exit('run with assertions enabled')
    stats(args.source,args.save,args.checker.resolve() if args.checker else None)
    if args.checker:print('The strict checker accepted all 8 bounded induction axioms with their universal closures.')
    if args.test:
        partial_rows()
        finite()
