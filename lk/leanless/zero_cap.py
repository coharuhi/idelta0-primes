"""One cap-one prefix theorem suffices for both actual caps. The primitive
output uses R at even addresses for the weight and odd ones for the candidate.
"""
from common import *
from proof.library.wide_schema import rule
from leanless.tiny import decide


def main():
    setup('certs/narrow/zero_cap.lk')
    Z,O=W.Z,W.O
    h,B,U,b,N=xs=list(map(V,range(1800,1805)))
    i,j=V(1810),V(1811)
    t,v,x,y,p,q,r=map(V,range(3906,3913))
    def weight(t,v):return R(twice(t),v)
    def old(t,v):return R(suc(twice(t)),v)
    mask=Ball(i,N,Ball(j,B,IF(weight(i,j),EQ(j,Z))))
    def graph(t,v):return AND(IF(mask,EQ(v,Z)),IF(-mask,old(t,v)))
    sites={}
    def schema(g,k):
        def mk(op,*args):
            if op!='G':return W.syntax(op,*args)
            a,c=args[5:7]
            sites[old(a,c)]=graph(a,c)
            return g(a,c)
        return rule(mk,sub,*xs,k,i,j,weight(i,j))
    given=hyp(schema(old,O))
    first,second=schema(graph,O),schema(graph,Z)
    def expose(f):
        fs=[]
        for _ in range(11):
            _,a,f=W.expr[f]
            fs.append(-a)
        return fs,f
    def zero(m,f,k):
        fs,target=expose(f)
        small=lt_trans(pa(6),hyp(fs[4]))
        def out(t,u):return use(proj(hyp(graph(t,u)),0),m)
        init=pair(intro(mask,refl(Z)),intro(-mask,absurd(m,hyp(-mask),old(t,Z))))
        exists=gen(t,give(Bex(v,B,graph(t,v)),Z,small,init))
        cap=gen(t,intro_all([(x,B)],intro(graph(t,x),left(flip(out(t,x)),pa(5,mul(N,k))))))
        uniq=gen(t,intro_all([(x,B),(y,B)],intros([graph(t,x),graph(t,y)],trans(out(t,x),flip(out(t,y))))))
        base=intro_all([(p,B)],intro(graph(Z,p),out(Z,p)))
        w=use(inst(inst(m,t,hyp(LT(t,N))),r,hyp(LT(r,B))),hyp(weight(t,r)))
        eq=combine(out(suc(t),p),flip(out(t,q)),flip(pa(1,q)),lift(flip(w),lambda a:add(q,a)))
        for arg,test in [(r,weight(t,r)),(q,graph(t,q)),(p,graph(suc(t),p))]:
            eq=intro_all([(arg,B)],intro(test,eq))
        step=intro_all([(t,N)],eq)
        th=pack(exists,cap,uniq,base,step)
        assert th.f==target
        return intros(fs,th)
    def nonzero(m):
        fs,target=expose(second)
        bound=inst(at(hyp(fs[6]),i),j,hyp(LT(j,B)))
        le=use(bound,hyp(weight(i,j)))
        eq=tri(j,Z,lambda a:absurd(a,pa(5,j),EQ(j,Z)),lambda a:a,lambda a:absurd(a,le,EQ(j,Z)))
        bad=intro_all([(i,N),(j,B)],intro(weight(i,j),eq))
        trivial=intros(fs,absurd(bad,m,target))
        def align(pr,g):
            f=pr.f
            if f==g:return pr
            if sites.get(f)==g:
                return pair(intro(mask,absurd(m,hyp(mask),W.expr[-W.expr[-g][1]][2])),intro(-mask,pr))
            if sites.get(g)==f:return use(proj(pr,1),m)
            if f<0 or g<0:return prove_by_contra(-g,pr,align(hyp(-g),-f))
            op,i,j=W.expr[f]
            o,x1,y1=W.expr[g]
            assert op==o and g>0
            if op=='E':return unpack(pr,x1,lambda v:choose(g,x1,align(v,y1)))
            assert op=='|'
            def place(i,t,z):
                a=align(hyp(i),t)
                return Fact(g,a.ctx,line('or',line('w',a.n,z),x1,y1))
            return cases(pr,place(i,x1,y1),place(j,y1,x1))
        return pair(align(given,first),trivial)
    result=decide(mask,lambda m:pair(zero(m,first,O),zero(m,second,Z)),nonzero)
    W.finish(gens(xs,intro(given.f,result)))


if __name__=='__main__':main()
