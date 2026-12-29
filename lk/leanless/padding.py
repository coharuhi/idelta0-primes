"""Both totality and collision are preserved in both directions. No choice of a function."""
from common import *
from leanless.tiny import vs,some
from proof.library.large_normal import setup_normal
import polynomial as P
import amplify as amp


def shape(n,h):
    return twice(n),twice(twice(h)),add(twice(h),h)


def copy_rows(n,h):
    m,u,v=shape(n,h)
    a,s,t=vs(1960,3)
    def g(x,y):
        return some([(a,u),(s,m),(t,n)],
            conj(EQ(x,amp.code(m,a,s)),EQ(y,amp.code(n,a,t)),R(s,t)))
    return g


def prove(n,h,pos,room):
    norm,adj,derive=setup_normal()
    z=W.Z
    m,u,v=shape(n,h)
    g=copy_rows(n,h)
    x,w,y=vs(142,3)
    a,s,t,b,r,k=vs(1970,6)
    pm=twice_pos(pos)
    ph=lt_le(pos,room)
    pu=twice_pos(twice_pos(ph))
    lp=D.add_r(room,n)
    lm=le_le(lp,D.plus_l(h,room))
    mu=le_le(lm,D.in_sum(twice(h),twice(h)))
    nv=le_le(room,
           right(pa(3,h,twice(h)),D.in_sum(h,twice(h))))
    def initial(base,x):
        return flip(combine(lift(pa(9,base),lambda q:add(q,x)),pa(3,z,x),pa(1,x)))
    def zero_block(x,y,lx,ly,rel):
        return intro_exists(g(x,y),[(z,pu),(x,lx),(y,ly)],pack(initial(m,x),initial(n,y),rel))
    orig=amp.total(m,n)
    padded=amp.total(u,v,g)
    hit=amp.collision(m,n)
    large=amp.collision(u,v,g)
    lx=hyp(LT(x,u))
    def divide(l0,ls,repr):
        lq=lt_le(l0,D.discard(x,u,lx))
        low,_=D.under(m,x,pm,a,s,ls,repr)
        small=le_lt(low,lx)
        d=mul(n,a)
        bad=hyp(LE(twice(h),d))
        larger=derive(u,mul(m,a),bad,bad)
        ok=prove_by_contra(bad.f,small,larger)
        def pair0(lt,rel):
            target=amp.code(n,a,t)
            upper=lt_trans(add_lt(ok,t),D.add_l(twice(h),lt_le(lt,room)))
            rep=intro_exists(g(x,target),[(a,lq),(s,ls),(t,lt)],pack(repr,refl(target),rel))
            return give(Bex(y,v,g(x,y)),target,upper,rep)
        return get(inst(hyp(orig),s,ls),t,pair0)
    d=wrap_ex(at(use(at(D.div,m),pm),x),[a,s],divide)
    forward=intro(orig,intro_all([(x,u)],d))
    lx=hyp(LT(x,m))
    def project(ly,row):
        def read(la,ls,lt,data):
            code,_,rel=split(data,3)
            _,eq=amp.identify(m,x,pm,a,s,z,x,ls,lx,code,initial(m,x))
            return give(Bex(y,n,R(x,y)),t,lt,rw(eq,lambda i:R(i,t),rel))
        return wrap_ex(row,[a,s,t],read)
    d=get(inst(hyp(padded),x,lt_le(lx,mu)),y,project)
    backward=intro(padded,intro_all([(x,m)],d))
    def pad(lx,lw,ly,data):
        left0,right0,ne=split(data,3)
        return intro_exists(large,[(x,lt_le(lx,mu)),(w,lt_le(lw,mu)),(y,lt_le(ly,nv))],
             pack(zero_block(x,y,lx,ly,left0),zero_block(w,y,lw,ly,right0),ne))
    up=intro(hit,wrap_ex(hyp(hit),[x,w,y],pad))
    def reflect(lx,lw,ly,data):
        left0,right0,ne=split(data,3)
        def first(la,ls,lt,f):
            x0,y0,rel=split(f,3)
            def second(lb,lr,lk,g0):
                w0,y1,rel2=split(g0,3)
                qa,rt=amp.identify(n,y,pos,a,t,b,k,lt,lk,y0,y1)
                sr=hyp(EQ(s,r))
                same=combine(x0,P.both(qa,sr,amp_code),flip(w0))
                neq=prove_by_contra(sr.f,same,ne)
                both=pack(rel,rw(flip(rt),lambda j:R(r,j),rel2),neq)
                return intro_exists(hit,[(s,ls),(r,lr),(t,lt)],both)
            return wrap_ex(right0,[b,r,k],second)
        def amp_code(i,j):return amp.code(m,i,j)
        return wrap_ex(left0,[a,s,t],first)
    down=intro(large,wrap_ex(hyp(large),[x,w,y],reflect))
    return pack(forward,backward,up,down)


def main():
    setup('certs/narrow/padding.lk')
    P.init()
    n,h=vs(1950,2)
    p,q=map(hyp,[LT(W.Z,n),LE(n,h)])
    ans=prove(n,h,p,q)
    W.finish(gens([n,h],intros([p.f,q.f],ans)))
    print('padding',W.total_lines)


if __name__=='__main__':main()
