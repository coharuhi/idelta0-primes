"""An ordinary LK proof that updatable short rows furnish a decoder
for a whole binary tree. The base decoder can be partial, and an update
is required to preserve only the earlier defined entries.
"""
from functools import cache
from pathlib import Path
import sys
import inst as specialize
from common import *
from leanless.tiny import some,every,many

# The prediction writers use flat imports, as in their theory build.
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(root/'proof'/k) for k in ('prediction','library','capacity')]
import diagonal as G
import accept as T
import row as Q
import smooth as S


def names(start,n):return [V(i) for i in range(start,start+n)]


def init(path):
    global B,L,Z,O,one,pr,func,leaf,link0,link1,join
    global p,x,a,k,old,index,value,word,read,alt,step
    T.init(path)
    W.subst_lemma=cache(W.subst_lemma)
    B,L,Z,O=T.B,T.L,T.Z,T.O
    # The original diagonal uses B <= L. Here the width L is independent.
    one=hyp(LT(O,L))
    Q.one_le=one
    Q.two_le=D.discard(O,L,one)
    pr,func=T.pr,T.func
    p,x,a,k=G.p,G.x,G.a,G.k=names(460,4)
    G.B,G.L,G.Z,G.O=B,L,Z,O
    old,index,value,word,read,alt,step=names(500,7)
    leaf=bottom()
    link0,link1=branch(True),branch(False)
    join=Q.pair_rows(pr)


def run(k,s,x,w):
    return Bex(T.c,B,conj(Q.entry(T.c,k,s),Q.entry(T.c,O,w),T.trace(T.c,k,x)))


def bottom():
    x,s,a,y=names(515,4)
    ls,ly=hyp(LT(s,B)),hyp(LT(y,B))
    l1=lt_trans(one,at(D.gt,L))
    acc=run(O,s,x,y)
    def found(la,data):
        r,z,_=split(data,3)
        return Q.same(func,a,O,la,l1,Q.d1,s,y,ls,ly,r,z)
    fwd=get(hyp(acc),a,found)
    def make(la,body):
        t=T.t
        dt=hyp(S.dy(t))
        bad=use(pa(7,t),proj(dt,0))
        out=absurd(hyp(LT(t,O)),bad,T.edge(a,t,x))
        tr=gen(t,intros([LT(t,O),dt.f],out))
        r=proj(body,0)
        return give(acc,a,la,pack(r,rw(hyp(EQ(s,y)),lambda w:Q.entry(a,O,w),r),tr))
    back=get(Q.update(pr,Z,O,s,Q.pB,l1,Q.d1,ls),a,make)
    return gens([x,s,y],intros([ls.f,ly.f],pair(intro(acc,fwd),intro(EQ(s,y),back))))


def branch(is_left):
    k,x,a,b,y,z,m,n,w=names(520,9)
    flag,val=T.at_bit(k,x,a,b,is_left)
    hs=[S.dy(k),LT(twice(k),suc(L)),LT(a,B),LT(b,B),flag,val,LT(w,B)]
    dk,lk,la,lb,flag,val,lw=map(hyp,hs)
    d2=use(at(Q.dbl,k),dk)
    up=add_pos_left(k,proj(dk,0))
    k1=lt_trans(up,lk)
    lo,hi=run(k,b,x,w),run(twice(k),a,x,w)
    def shorten(ly,data):
        root,last,tr=split(data,3)
        def final(lm,ln,bits):
            orig,nxt,split_=split(bits,3)
            eq=Q.same(func,y,twice(k),ly,lk,d2,m,a,lm,la,orig,root)
            got=use(proj(split_,0 if is_left else 1),flag)
            coord=O if is_left else T.two
            out=rw(eq,lambda s:Q.entry(s,coord,n),got)
            bound=lt_trans(one,at(D.gt,L)) if is_left else D.bounded_succ(Q.two_le)
            unique=Q.same(func,a,coord,la,bound,Q.d1 if is_left else Q.d2,n,b,ln,lb,out,val)
            current=rw(unique,lambda s:Q.entry(y,k,s),nxt)
            t=T.t
            shorter=gen(t,intro(LT(t,k),inst(tr,t,lt_trans(hyp(LT(t,k)),up))))
            return give(lo,y,ly,pack(current,last,shorter))
        return wrap_ex(use(inst(tr,k,up),dk),[m,n],final)
    def extend(ly,info):
        prev,last,tr=split(info,3)
        def change(lz,body):
            root,kept=split(body)
            first=le_lt(use(pa(7,k),proj(dk,0)),up)
            finish=Q.preserved(kept,O,first,Q.d1,w,lw,last)
            mid=Q.preserved(kept,k,up,dk,b,lb,prev)
            prior=T.copied(tr,kept,y,z,k,x,dk)
            lastbit=intro_exists(T.edge(z,k,x),[(a,la),(b,lb)],pack(root,mid,T.choice(k,x,a,b,flag,val,is_left)))
            t=T.t
            dt,lt=map(hyp,[S.dy(t),LT(t,twice(k))])
            def greater(gt):return absurd(lt,apply(at(Q.order,k,t),dk,dt,gt),T.edge(z,t,x))
            step=tri(t,k,lambda l:use(inst(prior,t,l),dt),
                     lambda e:rw(flip(e),lambda i:T.edge(z,i,x),lastbit),greater)
            full=gen(t,intros([lt.f,dt.f],step))
            return give(hi,z,lz,pack(root,finish,full))
        return get(Q.update(pr,y,twice(k),a,ly,lk,d2,la),z,change)
    answer=pair(intro(hi,get(hyp(hi),y,shorten)),intro(lo,get(hyp(lo),y,extend)))
    return gens([k,x,a,b,w],intros(hs,answer))


def chosen(k,s,x,v):
    return AND(run(k,s,x,v),Ball(alt,B,IF(run(k,s,x,alt),EQ(alt,v))))


def single(k,s,x,v,w,lv,first,second):
    return use(inst(proj(second,1),v,lv),proj(first,0))


def basic():
    return [Q.b0.f,one.f,Q.dyL.f,func.f,pr.f]

def target(t,v):
    same=EQ(t,index)
    return AND(IF(same,EQ(v,value)),IF(-same,chosen(L,old,t,v)))


def target_unique(t,v,w,lv,first,second):
    def equal(eq):
        return trans(use(proj(first,0),eq),flip(use(proj(second,0),eq)))
    def diff(ne):
        return single(L,old,t,v,w,lv,use(proj(first,1),ne),use(proj(second,1),ne))
    return Q.by_cases(EQ(t,index),equal,diff)


def statement(r,b,s):
    return Ball(x,L,IF(T.region(r,b,x),Ball(word,B,
                       IF(target(x,word),chosen(r,s,x,word)))))


def represented(r,b):
    return Bex(a,B,statement(r,b,a))


def universal(r):
    return Ball(p,L,represented(r,p))


def leaf_case():
    lx=hyp(LT(x,L))
    loc=hyp(T.region(O,p,x))
    lo,hi=split(loc)
    px=D.anti(left(S.one_l(p),lo),D.from_succ(x,p,H(S.one_l(suc(p)),hi)))
    lw=hyp(LT(word,B))
    goal=hyp(target(x,word))
    test=rw(flip(px),lambda t:target(t,word),goal)
    request=Bex(read,B,target(p,read))
    def make(s,ls,body):
        return give(represented(O,p),s,ls,
                    gen(x,intros([lx.f,loc.f],gen(word,intros([lw.f,goal.f],body)))))
    def yes(ln,seen):
        eq=target_unique(p,word,read,lw,test,seen)
        whole=apply(at(leaf,x,read,word),ln,lw)
        got=use(proj(whole,1),flip(eq))
        live=hyp(LT(alt,B))
        back=apply(at(leaf,x,read,alt),ln,live)
        seen0=hyp(run(O,read,x,alt))
        same=trans(flip(use(proj(back,0),seen0)),flip(eq))
        out=pair(got,gen(alt,intros([live.f,seen0.f],same)))
        return make(read,ln,out)
    def no(missing):
        witness=give(request,word,lw,test)
        return make(Z,Q.pB,absurd(witness,missing,chosen(O,Z,x,word)))
    ans=Q.by_cases(request,lambda f:get(f,read,yes),no)
    return gen(p,intro(LT(p,L),ans))


def cover(k,dk,all_,y):
    def outside(le):
        lx,rx=hyp(LT(x,L)),hyp(T.region(k,y,x))
        small=le_lt(le_le(D.factor(proj(dk,0),y),proj(rx,0)),lx)
        out=absurd(small,le,Ball(word,B,IF(target(x,word),chosen(k,Z,x,word))))
        return give(represented(k,y),Z,Q.pB,gen(x,intros([lx.f,rx.f],out)))
    return Q.by_cases(LT(y,L),lambda t:inst(all_,y,t),outside)


def merge(r,dr,lr,subtree):
    l,u,c=names(470,3)
    def first(ll,low):
        def second(lu,high):
            def parent(lc,both):
                lx,loc=hyp(LT(x,L)),hyp(T.region(twice(r),p,x))
                lw,goal=hyp(LT(word,B)),hyp(target(x,word))
                def step_case(side,yes):
                    region,flag=G.subinterval(r,p,x,dr,loc,yes,side)
                    table,child,child_lt,link,entry=(low,l,ll,link0,proj(both,0)) if yes else (high,u,lu,link1,proj(both,1))
                    prev=use(inst(use(inst(table,x,lx),region),word,lw),goal)
                    def relation(v,lv):
                        return apply(at(link,r,x,c,child,v),dr,lr,lc,child_lt,flag,entry,lv)
                    hit=use(proj(relation(word,lw),1),proj(prev,0))
                    lv=hyp(LT(alt,B))
                    cur=hyp(run(twice(r),c,x,alt))
                    smaller=use(proj(relation(alt,lv),0),cur)
                    same=use(inst(proj(prev,1),alt,lv),smaller)
                    return pair(hit,gen(alt,intros([lv.f,cur.f],same)))
                rule=Q.by_cases(T.low(r,p,x),lambda t:step_case(t,True),lambda t:step_case(t,False))
                table=gen(x,intros([lx.f,loc.f],gen(word,intros([lw.f,goal.f],rule))))
                return give(represented(twice(r),p),c,lc,table)
            return get(many(join,(l,ll),(u,lu)),c,parent)
        return get(cover(r,dr,subtree,suc(twice(p))),u,second)
    both=get(cover(r,dr,subtree,twice(p)),l,first)
    return gen(p,intro(LT(p,L),both))


def realize():
    # Use the same strong induction on dyadic widths as the first diagonal.
    G.leaf_case,G.merge,G.universal=leaf_case,merge,universal
    proof=G.realize()
    initial=inst(proof,Z,lt_trans(pa(6),one))
    def finish(la,body):
        lx=hyp(LT(x,L))
        zero=left(flip(pa(9,L)),pa(5,x))
        top=H(flip(combine(lift(S.zero_l(O),lambda s:mul(L,s)),pa(10,L))),lx)
        rule=use(inst(body,x,lx),pair(zero,top))
        return gen(x,intro(lx.f,rule))
    result=Bex(a,B,Ball(x,L,Ball(word,B,IF(target(x,word),chosen(L,a,x,word)))))
    ans=get(initial,a,lambda la,body:give(result,a,la,finish(la,body)))
    assert ans.ctx<=set(basic()),[show(f) for f in ans.ctx-set(basic())]
    return gens([old,index,value],ans)


# The old diagonal is applied only once, to a different graph. Each of its
# dyadic addresses k <= B is sent to floor(log2 k) < L. All substitutions
# below emit proofs in the object language.
def coded(c,k,w):
    i=V(570)
    return Bex(i,L,AND(log(k,i),chosen(L,c,i,w)))


def diagonal_instance():
    def renamed(j):
        return 1000+j if 400<=j<500 else j
    def atom(pair,w):
        op,prod,c=W.expr[pair]
        op2,k,base=W.expr[prod]
        assert (op,op2,base)==('+','*',V(1400)),(show(pair),show(w))
        return coded(c,k,w)
    instance=specialize.copy('narrow/dyadic_update',atom,renamed)
    return apply(at(instance,B,B),Q.b0,pa(15,B),hyp(S.dy(B)))


def log_proofs(folder):
    global log,total,laws,mono
    from concrete import logarithm,permutation
    log=logarithm()
    ren=permutation()
    total=specialize.copy('log_total_full',EQ,ren)
    laws=specialize.copy('log_rules_full',EQ,ren)
    mono=apply(specialize.copy('mono',log,directory=folder),total,laws)


def functional():
    c,k,u,v=names(1402,4)
    i,j,r=names(580,3)
    dk=hyp(S.dy(k))
    lu=hyp(LT(u,B))
    def first(li,d1):
        def second(lj,d2):
            def common(lr,proof):
                uniq=proj(proof,1)
                eq=trans(use(at(uniq,i),proj(d1,0)),flip(use(at(uniq,j),proj(d2,0))))
                move=rw(eq,lambda t:chosen(L,c,t,u),proj(d1,1))
                return single(L,c,j,u,v,lu,move,proj(d2,1))
            return get(use(at(total,k),proj(dk,0)),r,common)
        return get(hyp(coded(c,k,v)),j,second)
    result=get(hyp(coded(c,k,u)),i,first)
    both=intros([coded(c,k,u),coded(c,k,v)],result)
    return intro_all([(c,B),(k,suc(B))],intro(dk.f,intro_all([(u,B),(v,B)],both)))


def miss(folder):
    log_proofs(folder)
    return use(diagonal_instance(),functional())

def ltaddress(j,k,i,m,dj,dk,ji,km,lt):
    # For dyadic j < k we have 2j <= k.
    le=apply(at(Q.order,j,k),dj,dk,lt)
    shift=proj(use(at(proj(laws,1),j,i),ji),0)
    d2=use(at(Q.dbl,j),dj)
    step=apply(at(mono,twice(j),k,suc(i),m),proj(d2,0),proj(dk,0),shift,km,le)
    return lt_le(at(D.gt,i),step)


def build(path):
    init(str(path))
    tree=realize()
    missed=miss(Path(path).parent)
    b=V(508)
    b_log,b_fit=map(hyp,[log(B,b),LT(b,L)])
    c,k,u,out,j,w=map(V,[1402,1403,1404,1406,1407,1408])
    m,i=names(590,2)
    def slot(lc,lk,info):
        dk,fail=split(info)
        def address(lm,data):
            km=proj(data,0)
            le=apply(at(mono,k,B,m,b),proj(dk,0),Q.pB,km,b_log,D.from_succ(k,B,lk))
            fit=le_lt(le,b_fit)
            def value_case(lu,forbid):
                def copied(lo,record):
                    def seen(x,lx,v,lv,condition):
                        return use(inst(inst(record,x,lx),v,lv),condition)
                    same=EQ(m,m)
                    trivial=intro(-same,absurd(refl(m),hyp(-same),chosen(L,c,m,u)))
                    current=seen(m,fit,u,lu,pair(intro(same,refl(u)),trivial))
                    written=give(coded(out,k,u),m,fit,pair(km,current))
                    lt,dj,lw=map(hyp,[LT(j,k),S.dy(j),LT(w,B)])
                    past=hyp(coded(c,j,w))
                    def saved(li,previous):
                        ji,hit=split(previous)
                        earlier=ltaddress(j,k,i,m,dj,dk,ji,km,lt)
                        eq=EQ(i,m)
                        bad=D.L(hyp(eq),earlier)
                        first=intro(eq,absurd(bad,pa(15,m),EQ(w,u)))
                        kept=seen(i,li,w,lw,pair(first,intro(-eq,hit)))
                        return give(coded(out,j,w),i,li,pair(ji,kept))
                    saved_all=gen(j,intros([lt.f,dj.f],gen(w,intros([lw.f,past.f],get(past,i,saved)))))
                    witness=give(-forbid.f,out,lo,pair(written,saved_all))
                    return absurd(witness,forbid,Q.missed())
                return get(at(tree,c,m,u),out,copied)
            return get(fail,u,value_case)
        return get(use(at(total,k),proj(dk,0)),m,address)
    out0=wrap_ex(missed,[c,k],slot)
    proof=cut(Q.full(),out0)
    result=prove_by_contra(-Q.missed(),proof,hyp(-Q.missed()))
    assumptions=[Q.b0.f,one.f,Q.dyL.f,S.dy(B),b_log.f,b_fit.f,func.f]
    assert set(result.ctx)<=set(assumptions)
    W.finish(gens([B,L,b],intros(assumptions,result)))


if __name__=='__main__':build(sys.argv[1])
