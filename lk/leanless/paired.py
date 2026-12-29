"""Both sides of the common-sample estimate, with the same word for all rows."""
from common import *
from leanless import linear as A
from leanless.tiny import some, every, vs
from leanless.clock import law
from proof.library.large_normal import setup_normal
import leanless.tiny as Y
import reuse


def match(v,l):
    p,q=vs(1200,2)
    return some([(p,suc(j)),(q,suc(j))],conj(A.threshold(t,l,j,p),A.threshold(v,l,j,q),EQ(add(p,q),j)))


def merge_row():
    f=hyp(A.row(t,j,i,x,a,y,c))
    g=hyp(A.row(v,j,i,x,b,y,d))
    pair0=hyp(match(v,i))
    sign,_,left0=split(f,3)
    _,_,right0=split(g,3)
    p,q=vs(1200,2)
    def got(lp,lq,data):
        r,s,e=split(data,3)
        pa0=use(inst(left0,p,lp),r)
        pb0=use(inst(right0,q,lq),s)
        def branch(odd):
            event=hyp(A.isdigit(y,x,odd))
            eq1=use(proj(pa0,not odd),event)
            eq2=use(proj(pb0,not odd),event)
            def together(e1,e2):
                k,z=D.data(e1)
                w,u=D.data(e2)
                return trans(lift(e1,lambda a0:add(a0,w)),lift(e2,lambda b0:add(z,b0)))
            if odd:
                return combine(together(eq1,eq2),four(a,p,b,q),lift(e,lambda k:add(add(a,b),k)))
            both=combine(pa(3,j,add(c,d)),lift(flip(e),lambda z:add(add(c,d),z)),
                       four(c,d,p,q),together(eq1,eq2),four(a,j,b,j),
                       flip(pa(2,add(a,b),j,j)),pa(3,add(add(a,b),j),j))
            return cancel_left(both,add(c,d),add(add(a,b),j))
        return cases(sign,branch(False),branch(True))
    lifted=wrap_ex(pair0,[p,q],got)
    return gens([t,v,j,i,x,a,b,y,c,d],intros([f.f,g.f,pair0.f],lifted))


def complement():
    join=merge_row()
    align=A.align()
    z=V(1180)
    ly,lc,ld=[hyp(LT(q,Q)) for q in (y,c,d)]
    params=[(y,Q),(c,Q),(d,Q)]
    def path2(k,u,p):return sub(A.path(j,k,u,p),t,v)
    def conditions(k):return Ball(V(1202),k,match(v,V(1202))),A.path(j,k,y,c),path2(k,y,d)
    def I(k):
        return IF(LT(k,suc(h)),every(params,chain(*conditions(k),EQ(add(c,d),mul(j,k)))))
    def close(k,p):
        return intro(LT(k,suc(h)),intro_all(params,intros(conditions(k),p)))
    _,p0,q0=map(hyp,conditions(Z))
    _,cz=A.val_zero(A.agg,t,t,y,c,ly,lc,p0)
    _,dz=A.val_zero(A.agg,t,v,y,d,ly,ld,q0)
    base=close(Z,combine(lift(dz,lambda s:add(c,s)),pa(1,c),cz,flip(pa(9,j))))
    agree,p1,q1=map(hyp,conditions(suc(i)))
    lt=A.restrict(hyp(LT(suc(i),suc(h))))
    # The induction variable must differ from the bound variable in match.
    k=V(1202)
    left0=intro_all([(k,i)],inst(agree,k,lt_trans(hyp(LT(k,i)),at(D.gt,i))))
    prev=left0
    def old_x(lx,la,g):
        one,f=split(g)
        xbit=proj(f,0)
        def old_z(lz,lb,r):
            two,g0=split(r)
            zbit=proj(g0,0)
            e=law(align,x,z,y,xbit,zbit)
            path0=rw(flip(e),lambda m:path2(i,m,b),two)
            step0=rw(flip(e),lambda m:A.row(v,j,i,m,b,y,d),g0)
            before=law(use(hyp(I(i)),lt_trans(lt,at(D.gt,h))),x,lx,a,la,b,lb,prev,one,path0)
            row0=law(join,t,v,j,i,x,a,b,y,c,d,f,step0,inst(agree,i,at(D.gt,i)))
            return combine(row0,lift(before,lambda u:add(u,j)),flip(D.succmul(j,i)))
        return wrap_ex(A.backward(A.agg,t,v,y,d,lt,ly,ld,q1),[z,b],old_z)
    out=wrap_ex(A.backward(A.agg,t,t,y,c,lt,ly,lc,p1),[x,a],old_x)
    return gens([t,v,j],induction(i,I(i),base,close(suc(i),out)))


def main():
    global h,rad,U,m,Q,L,T,Z,O,t,j,i,x,y,a,b,c,d,v
    A.init('certs/narrow/paired.lk')
    h,rad,U,m,Q,L,T=Y.params()
    Z,O=W.Z,W.O
    t,j,i,x,y,a,b,c,d=vs(1160,9)
    v=V(1195)
    comp=complement()
    b0,u,K,N=vs(1100,4)
    s=suc(b0)
    d0=suc(u)
    M=mul(d0,twice(mul(s,s)))
    J=add(M,mul(d0,suc(s)))
    cap=add(J,suc(suc(twice(M))))
    C=mul(M,suc(suc(s)))
    S=twice(s)
    guards=[*Y.assumptions(),LT(O,Q),LE(cap,L),LT(K,suc(Q)),Y.read(T,u,K),
               LT(N,suc(Q)),Y.read(T,M,N),LT(N,Q)]
    all0=apply(at(reuse.copy('narrow/weighted'),*Y.params(),b0,u,K,N),*map(hyp,guards))
    mh=le_le(le_le(D.in_sum(M,mul(d0,suc(s))),D.in_sum(J,suc(suc(twice(M))))),
             le_le(hyp(LE(cap,L)),Y.ht))
    ltM=D.bounded_succ(mh)
    word=V(1000)
    g=[LT(Z,j),LE(add(t,j),K),LE(add(v,j),K),LT(mul(C,j),Q),Ball(V(1202),M,match(v,V(1202)))]
    pos,lt,lv,room,rows=map(hyp,g)
    value=V(1191)
    def choose_word(lw,f):
        bound=lt_trans(lw,hyp(LT(N,Q)))
        def get1(lc,r):
            def get2(ld,z):
                r1,b1=split(r)
                r2,b2=split(z)
                budget=law(comp,t,v,j,M,ltM,word,bound,c,lc,d,ld,rows,r1,r2)
                body=pack(r1,b1,LE0(b2,budget))
                return give(Bex(value,Q,sub(body.f,c,value)),c,lc,body)
            return get(law(f,v,j,pos,lv,room),d,get2)
        claim=gens([t,v,j],intros(g,get(law(f,t,j,pos,lt,room),c,get1)))
        return give(Bex(word,N,claim.f),word,lw,claim)
    def LE0(b2,budget):
        return left(lift(budget,lambda n:mul(S,n)),left(flip(pa(14,S,c,d)),D.plus_l(mul(S,c),b2)))
    out=get(all0,word,choose_word)
    W.finish(gens([*Y.params(),b0,u,K,N],intros(guards,out)))


if __name__=='__main__':main()
