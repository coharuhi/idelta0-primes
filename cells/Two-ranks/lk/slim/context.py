"""Positive block sum with four nested quantifiers per level.
A challenge is the starting address. The tape is checked off the recursive
branch by a single copy of the digit-reading predicate.
"""
from common import *
from leanless.orbit import tape as a, packed
from leanless.orbit.tape import t,fs,axes,part,cons,specialize,names
from leanless.tiny import some, many, ors, decide, every
import flat
import sys
from functools import cache


def next_body(f,x):
    return W.sub(cons(f),W.expr[f][1],x)


def pick(f,*args):
    for x in args:
        f=next_body(f,x)
    return f


def ub(f,x):
    return -next_body(-f,x)


def all_as(target,x,p):
    _,u,g=W.expr[-target]
    assert p.f==-W.sub(g,u,x),(show(p.f,5),show(-W.sub(g,u,x),5))
    return Fact(target,p.ctx,W.line('all',p.n,u,-g,x))


def rule(r):
    return OR(AND(t.gate,AND(LT(Z,h),EQ(Q,mul(h,r)))),AND(-t.gate,EQ(r,Z)))


def rr(items,i,d):
    atoms=[AND(EQ(i,k),EQ(d,v)) for k,v in items]
    x=atoms[-1]
    for f in reversed(atoms[:-1]):x=OR(f,x)
    return x


def four_reads(j,x,y,v):
    return [(Z,Z),(j,x),(suc(j),y),(h,v)]


def check(c,j,x,y,v):
    i,d=names(7660,2)
    return every([(i,suc(h)),(d,suc(add(B,v)))],
                 IF(rr(four_reads(j,x,y,v),i,d),a.read(c,i,d)))


def upper_right(x,y):
    # y <= x+y
    return right(pa(3,y,x),D.in_sum(y,x))


def offer(c,j,x,y,v,reads):
    items=four_reads(j,x,y,v)
    i,d=names(7660,2)
    def feed(k,hypothesis):
        def take(here):
            e1,e2=split(here)
            n=rw(flip(e1),lambda l:a.read(c,l,items[k][1]),reads[k])
            return rw(flip(e2),lambda z:a.read(c,i,z),n)
        if k==3:return take(hypothesis)
        left,right=W.expr[hypothesis.f][1:]
        return cases(hypothesis,take(hyp(left)),feed(k+1,hyp(right)))
    which=rr(items,i,d)
    return intro_all([(i,suc(h)),(d,suc(add(B,v)))],intro(which,feed(0,hyp(which))))


def obtain(p,c,j,x,y,v,lj,lx,ly,index):
    requests=four_reads(j,x,y,v)
    k,r=requests[index]
    p0=at(D.zgt,h)
    sl=add_lt(lj,O)
    lk=[p0,lt_trans(lj,at(D.gt,h)),sl,at(D.gt,h)][index]
    def bound(low):
        return D.bounded_succ(le_le(weak_lt(low),D.in_sum(B,v)))
    lr=[at(D.zgt,add(B,v)),bound(lx),bound(ly),D.bounded_succ(upper_right(B,v))][index]
    def ready(g,ix):
        if ix==0:
            claim=pair(refl(k),refl(r))
            return claim if g==claim.f else ors(claim,W.expr[g][2])
        return ors(ready(W.expr[g][2],ix-1),W.expr[g][1],False)
    has=many(p,(k,lk),(r,lr))
    return use(has,ready(-W.expr[has.f][1],index))


def bank(level):
    return names(7680+4*(level%2),3)


def up(child,level):
    r,a0,w=bank(level)
    c,j,x,y=names(7530,4)
    row=some([(x,B),(y,B)],AND(EQ(y,add(x,w)),check(c,j,x,y,V0)))
    hits=Ball(j,h,IF(EQ(a0,add(S,mul(j,r))),row))
    hard=IF(t.gate,AND(LT(w,B),hits))
    easy=IF(-t.gate,EQ(w,V0))
    call=specialize(child,r,a0,T,w)
    entry=Bex(w,suc(add(B,V0)),pack_formula(hard,easy,call))
    move=Ball(a0,suc(add(S,Q)),IF(OR(t.gate,EQ(a0,S)),entry))
    lines=Bex(c,suc(mul(B,U)),AND(IF(t.gate,LT(c,mul(B,U))),move))
    return Bex(r,suc(Q),AND(rule(r),lines))


def pack_formula(gate,other,call):
    return AND(AND(gate,other),call)


def grow_guard():
    b=V(7511)
    fit=hyp(LE(Q,mul(h,b)))
    def good(p):
        seen,ok=split(p)
        ph,eq=split(ok)
        return cancel_times(ph,left(eq,fit))
    def stop(p):
        eq=proj(p,1)
        return left(flip(eq),pa(5,b))
    l,r=W.expr[rule(q)][1:]
    body=cases(hyp(rule(q)),good(hyp(l)),stop(hyp(r)))
    return gen(b,intros([rule(q),fit.f],body))


def small_back(f):
    old=up(f,1)
    no=hyp(-t.gate)
    c,r,g=names(7580,3)
    def tape(_,rows):
        now=inst(proj(rows,1),S,D.bounded_succ(D.in_sum(S,Q)))
        yes=use(now,ors(refl(S),t.gate,False))
        def take(lu,entry):
            tests,ans=split(entry)
            eq=use(proj(tests,1),no)
            return rw(eq,lambda z:specialize(f,r,S,T,z),ans)
        return get(yes,g,take)
    return get(hyp(old),r,lambda _,more:get(proj(more,1),c,tape))


def small_forward(f):
    stop=hyp(-t.gate)
    target=up(f,1)
    extra=pick(target,Z)
    mask=part(extra,0)
    option=ors(pair(stop,refl(Z)),W.expr[mask][1],False)
    tape=part(extra,1)
    header,rows=map(lambda i:part(pick(tape,Z),i),[0,1])
    s=V(7590)
    active,ex=W.expr[ub(rows,s)][1:]
    either=hyp(-active)
    eq=cases(either,absurd(stop,hyp(t.gate),EQ(s,S)),hyp(EQ(s,S)))
    clause=pick(ex,V0)
    tests,carry=part(clause,0),part(clause,1)
    ht=part(tests,0)
    hard=intro(t.gate,absurd(hyp(t.gate),stop,W.expr[ht][2]))
    easy=intro(-t.gate,refl(V0))
    proof=rw(flip(eq),lambda p:W.sub(f,S,p),hyp(f))
    assert carry==proof.f
    ready=give(ex,V0,D.bounded_succ(upper_right(B,V0)),pair(pack(hard,easy),proof))
    alls=all_as(rows,s,intro(LT(s,suc(add(S,Q))),intro(-active,ready)))
    hdr=intro(t.gate,absurd(hyp(t.gate),stop,W.expr[header][2]))
    shot=give(tape,Z,at(D.zgt,mul(B,U)),pair(hdr,alls))
    return give(target,Z,at(D.zgt,Q),pair(option,shot))


def lift_pair(begin,end,refs,bound,law,level):
    dg=LE(Q,mul(h,bound))
    via=t.exchange(law,bound,rule(q),dg,LE(q,bound))
    u=V(7592)
    args=[q,offset,u]
    one0=specialize(begin,q,offset,T,u)
    two0=specialize(end,q,offset,T,u)
    def relocate(f,g,ref):
        d=LE(Q,bound)
        pr=Fact(g,frozenset([d,f]),ref)
        rel=gens([Q,S,V0],intros([d,f],pr))
        dest=packed.one_at(rel,*args)
        return apply(dest,hyp(LE(q,bound)),hyp(specialize(f,q,offset,T,u))).n
    before=relocate(begin,end,refs[0]),relocate(end,begin,refs[1])
    table=dict(zip(bank(level),args))
    def push(f,g):
        if (f,g)==(one0,two0):return before,LE(q,bound)
        if (f,g)==(-one0,-two0):return before[::-1],LE(q,bound)
        if f<0:
            (p,r),d=push(-f,-g)
            return (r,p),d
        op,x,y=W.expr[f]
        _,i,j=W.expr[g]
        if op=='E':
            z=table.get(x,x)
            (p,r),d=push(W.sub(y,x,z),W.sub(j,i,z))
            p=W.line('all',W.line('ex',p,i,j,z),x,-y,z)
            r=W.line('all',W.line('ex',r,x,y,z),i,-j,z)
            return (p,r),d
        assert op=='|' and x==i and y!=j,(show(f,3),show(g,3))
        (p,r),d=push(y,j)
        if -x==rule(q):
            out=t.lift_pair(-y,-j,d,dg,(r,p),(-x,via))
            return out[::-1],dg
        return t.widen(f,g,d,(p,r)),d
    u0=up(begin,level)
    (one,two),test=push(u0,begin)
    assert test==dg
    nextb,steps=t.normalized(bound)
    return u0,nextb,(t.convert(one,steps),t.convert(two,steps))


def build(n,checkpoint=0):
    global earlier,previous
    earlier=[]
    u,v=up(t.small,1),t.small
    bound=O
    law=grow_guard()
    refs=(small_back(v).n,small_forward(v).n)
    for k in range(1,n):
        earlier.append((u,v,bound,refs))
        v0=u
        u,bound,refs=lift_pair(u,v,refs,bound,law,k+1)
        v=v0
    earlier.append((u,v,bound,refs))
    previous=v
    return u,v,bound,refs
raw_convert=fs.convert_inv


def convert(pr,length,cap,g,f,lemma):
    global inv_child
    fresh=raw_convert(pr,length,cap,g,f,lemma)
    if length==V(38):
        inv_child=fresh
    if length==mul(h,V(38)):
        bound=hyp(LT(cap,B))
        return intro(bound.f,use(fresh,bound))
    return fresh


def parent(l,pos,large,source):
    s,r,v=fs.trip
    hl=mul(h,l)
    x,y=source(s,r,v),fs.F(hl,s,r,v)
    cap=V(39)
    limit=hyp(LT(mul(h,cap),B))
    total,_,unique,_,_=split(use(inv_child,le_lt(D.factor(pos,cap),limit)),5)
    new=lambda q0:part(next_body(y,q0),1)
    old=W.expr[part(x,0)][2]
    c,j,a0,a1,w,u,o,z=names(7600,8)
    inner=lambda j:add(s,mul(j,l))
    child=lambda z,w:fs.named(previous,l,z,r,w)
    def forward(lc,data):
        head,rows,tail=split(data,3)
        ends=intro(large.f,lc)
        more=part(next_body(new(l),c),1)
        rulez=ub(more,z)
        active=hyp(-W.expr[rulez][1])
        dst=W.expr[rulez][2]
        def fill(lu,lower):
            tests=part(pick(dst,u),0)
            offsets=part(W.expr[part(tests,0)][2],1)
            high=hyp(LT(j,h))
            hit=hyp(EQ(z,inner(j)))
            needed=W.expr[ub(offsets,j)][2]
            def record(lo,hi,now):
                start,stop,step=split(now,3)
                case1=inst(step,u,lu)
                in0=-W.expr[case1.f][1]
                tested=use(case1,give(in0,z,loz,pair(hit,lower)))
                witness=offer(c,j,a0,a1,v,[head,start,stop,tail])
                return a.exists(needed,[(a0,lo),(a1,hi)],pair(tested,witness))
            loz=L(flip(hit),at(D.gt,inner(j)))
            pr=wrap_ex(inst(rows,j,high),[a0,a1],record)
            hits=all_as(offsets,j,intro(high.f,intro(hit.f,pr)))
            valid=pair(intro(large.f,pair(lu,hits)),intro(-large.f,absurd(large,hyp(-large.f),EQ(u,v))))
            under=D.bounded_succ(le_le(weak_lt(lu),D.in_sum(B,v)))
            return give(dst,u,under,pair(valid,fs.leave(lower,4)))
        ready=get(at(total,z,r),u,fill)
        everybody=all_as(more,z,intro(LT(z,suc(add(s,hl))),intro(active.f,ready)))
        return give(new(l),c,lt_trans(lc,at(D.gt,mul(B,U))),pair(ends,everybody))
    tape=get(use(proj(hyp(x),0),at(D.gt,h)),c,forward)
    cond=part(next_body(y,l),0)
    accept=ors(pack(large,pos,refl(hl)),W.expr[cond][2])
    fw=give(y,l,D.bounded_succ(D.factor(pos,l)),pair(accept,tape))
    def extract(_,cont):
        g,e=split(cont)
        yes,no=W.expr[g.f][1:]
        p=proj(proj(hyp(yes),1),1)
        eq=cases(g,p,absurd(large,proj(hyp(no),0),p.f))
        same=D.anti(cancel_times(pos,same_le(flip(eq))),cancel_times(pos,same_le(eq)))
        return rw(same,new,e)
    fresh=get(hyp(y),o,extract)
    def backward(_,data):
        header,rows=split(data)
        lc=use(header,large)
        target=next_body(old,c)
        goal=part(part(target,1),0)
        high=hyp(LT(j,h))
        raw=ub(goal,j)
        # h*l dominates j*l at j<h, using positivity of the child length.
        fit=D.bounded_succ(D.plus_l(s,D.times_r(weak_lt(high),hyp(LT(Z,l)))))
        ready=use(inst(rows,inner(j),fit),ors(large,EQ(inner(j),s)))
        def record(_,now):
            info,call=split(now)
            lu,checks=split(use(proj(info,0),large))
            line=use(inst(checks,j,high),refl(inner(j)))
            def got(lo,hi,body):
                inc,test=split(body)
                inputs=[obtain(test,c,j,a0,a1,v,high,lo,hi,k) for k in range(4)]
                step=part(part(pick(raw,a0,a1),1),1)
                active=hyp(LT(w,B))
                source0=hyp(-W.expr[ub(step,w)][1])
                def received(_,pair0):
                    same,co=split(pair0)
                    return rw(same,lambda z:child(z,w),co)
                other=get(source0,V(7610),received)
                claim=fs.enter(child(inner(j),u),call,4)
                compare=many(at(unique,inner(j),r),(u,lu),(w,active))
                match=apply(compare,claim,other)
                answer=trans(inc,lift(match,lambda z:add(a0,z)))
                checked=all_as(step,w,intro(active.f,intro(source0.f,answer)))
                r0=a.exists(raw,[(a0,lo),(a1,hi)],pack(inputs[1],inputs[2],checked))
                return pack(inputs[0],r0,inputs[3])
            return wrap_ex(line,[a0,a1],got)
        jth=get(ready,u,record)
        start,did,tail=split(jth,3)
        done=all_as(goal,j,intro(high.f,did))
        endpoint=inst(gen(j,intro(high.f,pair(start,tail))),Z,pos)
        body=give(old,c,lc,pack(proj(endpoint,0),done,proj(endpoint,1)))
        ok=at(D.gt,h)
        return pair(intro(ok.f,body),ors(ok,EQ(v,Z)))
    bw=get(fresh,c,backward)
    assert fw.f==y and bw.f==x
    return gens(fs.trip,pair(intro(x,fw),intro(y,bw)))


def init(path):
    packed.install()
    t.init(path,R)
    # A Python cache avoids the C recursion limit of functools.cache on
    # the spine of a graph with a hundred or more positive levels.
    known={}
    old=W.subst_lemma.__wrapped__
    def memo(*args):
        if args not in known:known[args]=old(*args)
        return known[args]
    W.subst_lemma=memo
    for name in ['h','B','U','b','K','N','params','Q','S','T','V0','q','a','w','aliases','Z','O']:
        val=getattr(t,name)
        setattr(fs,name,val)
        if name=='a':globals()['offset']=val
        elif name!='aliases':globals()[name]=val
    fs.build=build
    fs.base=base
    fs.parent=parent
    fs.convert_inv=convert
    fs.weight=R


def test(depth):
    top,child,bound,refs=build(1<<depth)
    d=LE(Q,bound)
    one=Fact(child,frozenset([d,top]),refs[0])
    two=Fact(top,frozenset([d,child]),refs[1])
    rel=intro(d,pair(intro(top,one),intro(child,two)))
    return gens([h,B,U,b,*axes()],rel)


def base(seed):
    s,r,v=fs.trip
    source=t.small
    yes=no=hyp(source)
    @cache
    def pos(e):
        if e==O:return pa(6)
        if e==h:return hyp(LT(Z,h))
        _,i,j=W.expr[e]
        return L(pa(9,i),D.mul_l(pos(i),pos(j)))
    for u,b,d,refs in earlier:
        gate=LE(Q,d)
        forward=Fact(b,frozenset([gate,u]),refs[0])
        backward=Fact(u,frozenset([gate,b]),refs[1])
        pr=gen(Q,intro(gate,pair(intro(u,forward),intro(b,backward))))
        fit=use(pa(7,d),pos(d))
        f,g=split(use(at(pr,O),fit))
        yes=use(g,yes)
        no=cut(use(f,hyp(W.sub(u,Q,O))),no)
    book=pair(intro(t.small,yes),intro(yes.f,no))
    eqv=gens(fs.trip,at(gens([S,T,V0],book),s,r,v))
    return fs.convert_inv(seed,O,K,lambda *vs:specialize(t.small,O,*vs),
                          lambda *vs:fs.F(O,*vs),eqv)


if __name__=='__main__':
    sys.setrecursionlimit(100000)
    init(sys.argv[1])
    depth=int(sys.argv[2])
    p=test(depth) if 'test' in sys.argv else fs.close(*fs.sum_proof(depth),depth)
    W.out.name=sys.argv[1]
    W.finish(p)
