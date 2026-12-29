"""A positive prefix counter. Every literal layer has one child and no R test."""
from common import *
from leanless.orbit import tape as a, packed
from leanless.orbit.tape import t,fs,axes,part,cons,specialize,names
from leanless.tiny import some, many, ors, decide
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
    # The body after choosing a value in a bounded universal.
    return -next_body(-f,x)


def app(p,*ts):
    return packed.one_at(p,*ts)


def aliases(child,q,s,v):
    return t.let(Q,q,t.let(S,s,t.let(V0,v,child)))


def rule():
    return OR(AND(t.gate,t.guard),AND(-t.gate,EQ(q,Z)))


def fields(child):
    c,j,x,y,u=vs0=names(7530,5)
    live=OR(-t.gate,LT(j,h))
    hard=conj(LT(x,B),LT(y,B),a.row(c,j,x,y),EQ(offset,add(S,mul(j,q))),LT(u,B),EQ(y,add(x,u)))
    easy=AND(EQ(offset,S),EQ(u,V0))
    tests=AND(IF(t.gate,hard),IF(-t.gate,easy))
    carry=aliases(child,q,offset,u)
    body=some([(x,suc(B)),(y,suc(B)),(offset,suc(add(S,mul(j,q)))),(u,suc(add(B,V0)))],
              AND(tests,carry))
    rows=Ball(j,suc(h),IF(live,body))
    ends=conj(LT(c,mul(B,U)),a.read(c,Z,Z),a.read(c,h,V0))
    return c,j,x,y,u,rows,ends


@cache
def up(child):
    c,j,x,y,u,rows,ends=fields(child)
    lines=Bex(c,suc(mul(B,U)),AND(IF(t.gate,ends),rows))
    return Bex(q,suc(Q),AND(rule(),lines))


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
    l,r=W.expr[rule()][1:]
    body=cases(hyp(rule()),good(hyp(l)),stop(hyp(r)))
    return gen(b,intros([rule(),fit.f],body))


def small_back(f):
    # For rank <=1, a positive layer asks the same question at rank zero.
    old=up(f)
    c,j,x,y,u,q,offset=names(7580,7)
    no=hyp(-t.gate)
    def enter_q(_,data):
        cond,ex=split(data)
        l,r=W.expr[cond.f][1:]
        eq=cases(cond,absurd(proj(hyp(l),0),no,EQ(q,Z)),proj(hyp(r),1))
        def tape(_,rows):
            now=inst(proj(rows,1),Z,at(D.zgt,h))
            yes=use(now,ors(no,LT(Z,h)))
            def take(lx,ly,la,lu,entry):
                tests,ans=split(entry)
                one,two=split(use(proj(tests,1),no))
                act=fs.leave(ans,3)
                for name,val in [(q,eq),(offset,one),(u,two)]:
                    k=act.f
                    act=rw(val,lambda v:W.sub(k,name,v),act)
                return act
            return wrap_ex(yes,[x,y,offset,u],take)
        return get(ex,c,tape)
    return get(hyp(old),q,enter_q)


def small_forward(f):
    s,v=names(7540,2)
    src=up(f)
    rename=lambda body:W.sub(W.sub(body,S,s),V0,v)
    source=rename(W.sub(f,Q,Z))
    stop=hyp(-t.gate)
    c,j,x,y,u,_,_=fields(f)
    extra=pick(rename(src),Z)
    mask=part(extra,0)
    option=ors(pair(stop,refl(Z)),W.expr[mask][1],False)
    tape=part(extra,1)
    header,rows=map(lambda i:part(pick(tape,Z),i),[0,1])
    target=ub(rows,j)
    live,ex=W.expr[target][1:]
    clause=pick(ex,Z,Z,s,v)
    tests,carry=part(clause,0),part(clause,1)
    ht=part(tests,0)
    hard=intro(t.gate,absurd(hyp(t.gate),stop,W.expr[ht][2]))
    easy=intro(-t.gate,pair(refl(s),refl(v)))
    claim=fs.enter(carry,hyp(source),3)
    p=pack(hard,easy)
    ok=at(D.zgt,B)
    ls=D.bounded_succ(D.in_sum(s,mul(j,Z)))
    lu=D.bounded_succ(right(pa(3,v,B),D.in_sum(v,B)))
    ready=a.exists(ex,[(Z,ok),(Z,ok),(s,ls),(v,lu)],pair(p,claim))
    alls=gen(j,intro(LT(j,suc(h)),intro(-live,ready)))
    hdr=intro(t.gate,absurd(hyp(t.gate),stop,W.expr[header][2]))
    shot=give(tape,Z,at(D.zgt,mul(B,U)),pair(hdr,alls))
    pr=give(rename(src),Z,at(D.zgt,Q),pair(option,shot))
    return use(at(gens([s,v],intro(source,pr)),S,V0),hyp(W.sub(f,Q,Z)))


def lift_pair(begin,end,refs,bound,law):
    dg=LE(Q,mul(h,bound))
    via=t.exchange(law,bound,rule(),dg,LE(q,bound))
    v=V(36)
    inner=W.line('eq',v,Q,q,LT(bound,v))
    def push(f,g):
        if (f,g)==(begin,end):return refs,LE(Q,bound)
        if (f,g)==(-begin,-end):return refs[::-1],LE(Q,bound)
        if f<0:
            (p,r),d=push(-f,-g)
            return (r,p),d
        op,x,y=W.expr[f]
        _,i,j=W.expr[g]
        if op=='E':
            (p,r),d=push(y,j)
            p=W.line('all',W.line('ex',p,x,j,x),x,-y,x)
            r=W.line('all',W.line('ex',r,x,y,x),x,-j,x)
            return (p,r),d
        assert op=='|' and x==i and y!=j,(show(f,3),show(g,3))
        (p,r),d=push(y,j)
        if -x in (EQ(Q,q),rule()):
            d1,pr=(LE(q,bound),inner) if -x==EQ(Q,q) else (dg,via)
            out=t.lift_pair(-y,-j,d,d1,(r,p),(-x,pr))
            return out[::-1],d1
        return t.widen(f,g,d,(p,r)),d
    u=up(begin)
    (one,two),test=push(u,up(end))
    assert test==dg
    nextb,steps=t.normalized(bound)
    return u,nextb,(t.convert(one,steps),t.convert(two,steps))


def build(n,checkpoint=0):
    global earlier,previous
    earlier=[]
    u,v=up(t.small),t.small
    bound=O
    law=grow_guard()
    refs=(small_back(v).n,small_forward(v).n)
    for k in range(1,n):
        earlier.append((u,v,bound,refs))
        v0=u
        u,bound,refs=lift_pair(u,v,refs,bound,law)
        v=v0
    earlier.append((u,v,bound,refs))
    previous=v
    return u,v,bound,refs


def all_as(target,x,p):
    _,u,g=W.expr[-target]
    assert p.f==-W.sub(g,u,x),(show(p.f,5),show(-W.sub(g,u,x),5))
    return Fact(target,p.ctx,W.line('all',p.n,u,-g,x))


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
    # For an ordinary positive block the row witness contains the increment.
    # Existence and uniqueness of the lower graph make this equivalent to
    # the universal conditional in the reusable growth theorem.
    s,r,v=fs.trip
    hl=mul(h,l)
    x,y=source(s,r,v),fs.F(hl,s,r,v)
    cap=V(39)
    limit=hyp(LT(mul(h,cap),B))
    total,_,unique,_,_=split(use(inv_child,le_lt(D.factor(pos,cap),limit)),5)
    new=lambda q0:part(next_body(y,q0),1)
    whole=part(x,0)
    old=W.expr[whole][2]
    c,j,a0,a1,w,u,o=names(7600,7)
    inner=add(s,mul(j,l))
    child=lambda z,w:fs.named(previous,l,z,r,w)
    def forward(lc,data):
        head,rows,tail=split(data,3)
        ends=intro(large.f,pack(lc,head,tail))
        more=part(next_body(new(l),c),1)
        rulej=ub(more,j)
        active=hyp(-W.expr[rulej][1])
        small,higher=W.expr[active.f][1:]
        fj=cases(active,absurd(large,hyp(small),higher),hyp(higher))
        dst=W.expr[rulej][2]
        def record(lo,hi,now):
            start,stop,step=split(now,3)
            def got(lu,lower):
                data=pick(dst,a0,a1,inner,u)
                cond,call=part(data,0),part(data,1)
                case1=inst(step,u,lu)
                in0=-W.expr[case1.f][1]
                tested=use(case1,give(in0,inner,at(D.gt,inner),pair(refl(inner),lower)))
                witness=pack(lo,hi,pair(start,stop),refl(inner),lu,tested)
                ready=pair(intro(large.f,witness),intro(-large.f,absurd(large,hyp(-large.f),W.expr[part(cond,1)][2])))
                from_child=fs.leave(lower,4)
                exact=fs.enter(call,from_child,3)
                args=[(a0,lt_trans(lo,at(D.gt,B))),(a1,lt_trans(hi,at(D.gt,B))),
                      (inner,at(D.gt,inner)),(u,D.bounded_succ(le_le(weak_lt(lu),D.in_sum(B,v))))]
                return a.exists(dst,args,pair(ready,exact))
            return get(at(total,inner,r),u,got)
        p=wrap_ex(inst(rows,j,fj),[a0,a1],record)
        everybody=all_as(more,j,intro(LT(j,suc(h)),intro(active.f,p)))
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
        lc,head,tail=split(use(header,large),3)
        target=next_body(old,c)
        goal=part(part(target,1),0)
        high=hyp(LT(j,h))
        raw=ub(goal,j)
        def record(_,__,___,____,now):
            info,call=split(now)
            lo,hi,both,eq,lu,inc=split(use(proj(info,0),large),6)
            step=part(part(pick(raw,a0,a1),1),1)
            active=hyp(LT(w,B))
            source0=hyp(-W.expr[ub(step,w)][1])
            def received(_,pair0):
                same,got=split(pair0)
                return rw(same,lambda z:child(z,w),got)
            other=get(source0,V(7610),received)
            own=rw(eq,lambda z:specialize(previous,l,z,r,u),fs.leave(call,3))
            claim=fs.enter(child(inner,u),own,4)
            compare=many(at(unique,inner,r),(u,lu),(w,active))
            match=apply(compare,claim,other)
            answer=trans(inc,lift(match,lambda z:add(a0,z)))
            checked=all_as(step,w,intro(active.f,intro(source0.f,answer)))
            return a.exists(raw,[(a0,lo),(a1,hi)],pack(*split(both),checked))
        ready=use(inst(rows,j,lt_trans(high,at(D.gt,h))),ors(high,-large.f,False))
        jth=wrap_ex(ready,[a0,a1,o,u],record)
        done=all_as(goal,j,intro(high.f,jth))
        body=give(old,c,lc,pack(head,done,tail))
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
