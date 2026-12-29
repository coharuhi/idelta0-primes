"""Specialize the checked interval theorem to the exact budget, bind
the ten arguments of its graph, and spell out the public variable names.
"""
from functools import cache
from pathlib import Path
from common import *
from leanless import fastsum as fs, tower as tw
from leanless.parallel import simultaneous
from leanless.scale import raise_squares,squares,doublings
from leanless.orbit.packed import one_at
import flat,sys


def names(i,n):return list(map(V,range(i,i+n)))


def claims(n,c,graph,test,start=2262,idx=None):
    Z,O=W.Z,W.O
    l,a,x,y,w=names(start+1,5)
    i=V(start) if idx is None else idx
    total=All([l,a],chain(LT(Z,a),LE(add(l,a),n),Bex(x,suc(c),graph(l,a,x))))
    unique=All([l,a,x,y],chain(LT(Z,a),graph(l,a,x),graph(l,a,y),EQ(x,y)))
    unit=Ball(l,n,AND(IF(test(l),graph(l,O,c)),IF(-test(l),graph(l,O,Z))))
    join=All([l,a,x,y,w],chain(LT(Z,a),graph(l,a,x),graph(add(l,a),a,y),graph(l,twice(a),w),
                      AND(LE(twice(w),add(add(x,y),twice(O))),LE(add(x,y),add(twice(w),twice(O))))))
    def const(flag):
        promise=Ball(i,n,test(i) if flag else -test(i))
        return IF(promise,A(y,IF(graph(Z,n,y),EQ(y,c if flag else Z))))
    return conj(total,unique,unit,join,const(False),const(True))


def rename(p,g):
    if p.f==g:return p
    if p.f<0:
        assert g<0
        return prove_by_contra(-g,p,rename(hyp(-g),-p.f))
    op,i,j=W.expr[p.f]
    o,x,y=W.expr[g]
    assert op==o and g>0
    if op=='E':return unpack(p,x,lambda v:choose(g,x,rename(v,y)))
    assert op=='|',(show(p.f,5),show(g,5))
    def place(i,t,z):
        a=rename(hyp(i),t)
        return Fact(g,a.ctx,W.line('or',W.line('w',a.n,z),x,y))
    return cases(p,place(i,x,y),place(j,y,x))


def first(tree):
    q=-W.expr[-tree][1]
    for _ in range(6):q=W.expr[abs(q)][2]*(1 if q>0 else -1)
    return q


def alias(core,src):
    private=names(6800,len(src))
    lookup={x:i for i,x in enumerate(src)}
    body=core
    for x,y in zip(src,private):body=W.sub(body,x,y)
    assert W.masks[abs(body)]==sum(W.masks[t] for t in private)
    @cache
    def sealed(*args):
        f=body
        for x,t in reversed(list(zip(private,args))):f=tw.let(x,t,f)
        return f
    target=sealed(*src)
    fw=fs.enter(target,hyp(core),len(src))
    def open_form(h,eqs):
        if len(eqs)==len(private):
            render,pull=simultaneous(src,private,eqs)
            assert h.f==render(core)
            return cut(h,pull(core))
        def receive(b,g):
            e,p=split(g)
            return open_form(p,[*eqs,flip(e)])
        return get(h,private[len(eqs)],receive)
    bw=open_form(hyp(target),[])
    eq=gens(src[-3:],pair(intro(core,fw),intro(target,bw)))
    return sealed,eq


def prepare(proof,theta,axes,test):
    h,B,U,b,n,c=axes
    hs,_=flat.premises(one_at(proof,theta,*axes),7)
    high=D.in_sum(h,doublings(W.O,512))
    domain=hyp(LE(n,squares(h,42)))
    precision=hyp(LE(c,squares(h,9)))
    guards=[*hs[:4],LT(W.Z,h),domain.f,precision.f,hs[4]]
    body=apply(one_at(proof,theta,*axes),*map(hyp,hs[:5]),le_le(domain,raise_squares(high,42)),
               le_le(precision,raise_squares(high,9)))
    l,a,x,y,w=names(1930,5)
    head=[theta,*axes]
    xyz=names(6700,3)
    atom=first(body.f)
    for p,q in zip([l,a,x],xyz):atom=W.sub(atom,p,q)
    sealed,eq=alias(atom,[*head,*xyz])
    points=[(l,a,x),(l,a,y),(l,W.O,c),(l,W.O,W.Z),(add(l,a),a,y),(l,twice(a),w),(W.Z,n,y)]
    table={}
    for point in points:
        f,g=split(one_at(eq,*point))
        p,q=D.data(f)
        table[-p,q]=use(f,hyp(-p))
        table[q,-p]=use(g,hyp(q))
    graph=lambda *args:sealed(*head,*args)
    form=claims(n,c,graph,test,1929,V(1945))
    out=fs.change(body,form,table)
    final=rename(out,claims(n,c,graph,test))
    return gens([*axes,theta],intros(guards,final)),sealed,guards


def test(path):
    from assemble import read_goal
    setup(str(path/'envelope.lk'))
    t=V(4104)
    axes=names(6100,4)+names(6400,2)
    src=hyp(read_goal(path/'index1.goal'))
    # The smaller development certificate has one additional hypothesis.
    hs,body=flat.premises(one_at(src,t,*axes),8)
    pr=All([t,*axes],chain(*hs[:7],body.f))
    # For the syntax pilot only use a hypothesis with the desired seven guards.
    result,_,_=prepare(hyp(pr),t,axes,lambda i:R(i,t))
    W.finish(intro(pr,result))


sys.setrecursionlimit(50000)
if __name__=='__main__':test(Path(sys.argv[1]))
