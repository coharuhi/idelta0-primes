"""Incidence lemmas for the irreducible count. Only polynomial arithmetic here."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()/'poly/imports'))
from columns import *


def row_step(m,g,k):
    h,b,e,c=vv(4000,4)
    changed=difference(width(m),m,c,lambda j:mark(m,g,j),lambda j:mark(m,h,j),lambda i:mask(e,i))
    return Bex(h,g,Bex(b,suc(m),Bex(e,suc(m),Bex(c,suc(width(m)),
        conj(lead(h,b),dy(e),EQ(k,mul(e,b)),LE(add(c,m),width(m)),changed)))))


def row_lemma(mod,block):
    m,g,k,p,h,e,b,f=vv(4010,8)
    dm,large,bound,hg=map(hyp,[dy(m),LT(W.O,g),LT(g,twice(m)),lead(g,k)])
    pm=proj(dm,0)
    pg=nonzero(large)
    dk,kg,_=split(hg,3)
    km=prove_by_contra(LT(m,k),le_lt(kg,bound),spacing(m,k,dm,dk,hyp(LT(m,k))))
    def prime(_,data):
        hp,pg0=split(data)
        def divide(_,step):
            fs=mod.product_facts(p,h,g,step,pg)
            ph,lh=fs[1],use(fs[4],proj(hp,0))
            def first(_,ep):
                def second(_,hb):
                    whole=law(mod.product,p,h,g,e,b,ep,hb,step)
                    match=law(mod.laws(g,k,hg)[3],mul(e,b),whole)
                    de,db=proj(ep,0),proj(hb,0)
                    ebm=left(match,km)
                    bm=le_le(D.factor(proj(de,0),b),ebm)
                    em=le_le(right(pa(12,b,e),D.factor(proj(db,0),e)),ebm)
                    def found(lf,data):
                        fits=fit(m,f,pm,le_lt(last_le(lf),bound))
                        cm=le_le(weak_lt(add_pos_left(offset(m,f),pm)),fits)
                        return intro_exists(row_step(m,g,k),[(h,lh),(b,under(bm)),(e,under(em)),(offset(m,f),under(cm))],
                            pack(hb,de,match,fits,proj(data,1)))
                    return get(law(block,m,p,e,g,h,pm,hp,ep,pg,step),f,found)
                return get(law(mod.find,h,ph),b,second)
            return get(law(mod.find,p,nonzero(proj(hp,0))),e,first)
        return get(pg0,h,divide)
    result=get(law(mod.choose_prime,g,large),p,prime)
    return gens([m,g,k],intros([dm.f,large.f,bound.f,hg.f],result))


def column_lemma(mod):
    m,j,f,i,g,d,k=vv(4020,7)
    pm,lf,li,ji,lab=map(hyp,[LT(W.Z,m),LT(f,twice(m)),LT(i,m),EQ(j,slot(m,f,i)),label(f,i)])
    incidence=mark(m,g,j)
    def forward(h):
        def found(ld,lk,data):
            jk,_,dg=split(data,3)
            eq0,_=same_slot(m,pm,j,d,k,lk,jk,f,i,li,ji)
            return rw(eq0,lambda t:divides(t,g),dg)
        return wrap_ex(h,[d,k],found)
    def backward(h):
        return intro_exists(incidence,[(f,lf),(i,li)],pack(ji,lab,h))
    result=gen(g,deduce_iff(incidence,divides(f,g),forward,backward))
    return gens([m,j,f,i],intros([pm.f,lf.f,li.f,ji.f,lab.f],result))


def products(mod):
    f,e,c,d,q,r,x,y,b=vv(4030,9)
    hf,dc,match=map(hyp,[lead(f,e),dy(c),EQ(mul(e,c),d)])
    pe=proj(proj(hf,0),0)
    pf=lt_le(pe,split(hf,3)[1])
    hq=hyp(lead(q,c))
    hx=hyp(lead(x,d))
    # Keep the actual product in both directions for the two injections.
    def image(_,prod):
        top=rw(match,lambda t:lead(x,t),law(mod.product,f,q,x,e,c,hf,hq,prod))
        return give(Bex(x,twice(d),conj(lead(x,d),divides(f,x),polymul(f,q,x))),x,
                    split(top,3)[2],pack(top,mod.factor_of(f,q,x,prod,pf),prod))
    forward=gen(q,intro(hq.f,get(op(mod.ops,f,q)[1][0],x,image)))
    div=hyp(divides(f,x))
    def preimage(_,prod):
        pq=mod.product_facts(f,q,x,prod,lt_le(proj(proj(hx,0),0),split(hx,3)[1]))[1]
        def leading(_,top):
            z=law(mod.product,f,q,x,e,b,hf,top,prod)
            eq0=law(mod.laws(x,d,hx)[3],mul(e,b),z)
            same=cancel_product(pe,trans(flip(eq0),flip(match)))
            fixed=rw(same,lambda t:lead(q,t),top)
            return give(Bex(q,twice(c),AND(lead(q,c),polymul(f,q,x))),q,split(fixed,3)[2],pair(fixed,prod))
        return get(law(mod.find,q,pq),b,leading)
    back=gen(x,intros([hx.f,div.f],get(div,q,preimage)))
    both=gens([f,e,c,d],intros([hf.f,dc.f,match.f],pair(forward,back)))
    a,z,w=map(hyp,[polymul(f,q,x),polymul(f,q,y),polymul(f,r,x)])
    left0=gens([f,q,x,y],intros([a.f,z.f],law(op(mod.ops,f,q)[1][2],x,y,a,z)))
    return pack(both,left0,mod.cancel)


def primary_child(mod,p,f,h,hf,prod,large):
    u=V(2892)
    hp,hi,_=split(hf,3)
    c=mod.calc()
    flipprod=trans(c.law('*c',h,p),c.match(M(p,h),f,prod))
    hf0=c.finish(divide_on(mod,c,h,p,f,flipprod,nonzero(large)))
    lu,uh=hyp(LT(W.O,u)),hyp(divides(u,h))
    uf=mod.via(u,h,f,nonzero(hi),uh,hf0)
    rule=mod.dominant(f,p,hf,u,lu,uf)
    return pack(hp,large,intro_all([(u,suc(h))],intros([lu.f,uh.f],rule)))


def same_primary(mod):
    # For each fixed prime there is at most one primary of a given degree.
    p,B,f,g,a,h,k,e,b,d=vv(4050,10)
    def prop(f):
        return Ball(g,B,Ball(a,B,chain(primary(f,p),primary(g,p),lead(f,a),lead(g,a),EQ(f,g))))
    def step(ih):
        hf,hg,af,ag=map(hyp,[primary(f,p),primary(g,p),lead(f,a),lead(g,a)])
        lg=hyp(LT(g,B))
        large=proj(proj(hf,0),0)
        def divide_f(_,ph):
            fs=mod.product_facts(p,h,f,ph,nonzero(split(hf,3)[1]))
            def divide_g(_,pk):
                gs=mod.product_facts(p,k,g,pk,nonzero(split(hg,3)[1]))
                def prime(_,ep):
                    def first(_,bh):
                        def second(_,dk):
                            z=law(mod.product,p,h,f,e,b,ep,bh,ph)
                            w=law(mod.product,p,k,g,e,d,ep,dk,pk)
                            u=law(mod.laws(f,a,af)[3],mul(e,b),z)
                            v=law(mod.laws(g,a,ag)[3],mul(e,d),w)
                            bd=cancel_product(proj(proj(ep,0),0),trans(flip(u),v))
                            bk=rw(flip(bd),lambda t:lead(k,t),dk)
                            small=use(fs[4],large)
                            lk=lt_trans(use(gs[4],large),lg)
                            lb=le_lt(split(bk,3)[1],lk)
                            def big(h0):
                                def both(k0):
                                    hh=primary_child(mod,p,f,h,hf,ph,h0)
                                    kk=primary_child(mod,p,g,k,hg,pk,k0)
                                    return law(ih(h,small),k,lk,b,lb,hh,kk,bh,bk)
                                def impossible(ok):
                                    eq0=right(flip(ok),split(bk,3)[1])
                                    cap=H(lift(flip(D.anti(use(pa(7,b),proj(proj(bh,0),0)),eq0)),twice),split(bh,3)[2])
                                    return absurd(h0,D.from_succ(h,W.O,cap),EQ(h,k))
                                return with_le(use(pa(7,k),gs[1]),both,impossible)
                            def unit(oh):
                                eq0=right(flip(oh),split(bh,3)[1])
                                top=D.anti(use(pa(7,b),proj(proj(bh,0),0)),eq0)
                                cap=H(lift(flip(top),twice),split(bk,3)[2])
                                ok=D.anti(use(pa(7,k),gs[1]),D.from_succ(k,W.O,cap))
                                return trans(flip(oh),ok)
                            hk=with_le(use(pa(7,h),fs[1]),big,unit)
                            pg=rw(flip(hk),lambda t:polymul(p,t,g),pk)
                            return law(op(mod.ops,p,h)[1][2],f,g,ph,pg)
                        return get(law(mod.find,k,gs[1]),d,second)
                    return get(law(mod.find,h,fs[1]),b,first)
                return get(law(mod.find,p,nonzero(large)),e,prime)
            return get(mod.own(g,p,hg),k,divide_g)
        proved=get(mod.own(f,p,hf),h,divide_f)
        return intro_all([(g,B),(a,B)],intros([hf.f,hg.f,af.f,ag.f],proved))
    return gens([p,B],strong(f,prop,step,V(4060)))


def small_prime(mod):
    # A proper primary in the band [s^2,2s^2) has prime below 2s.
    s,f,p,h,e,b=vv(4070,6)
    ps,hf,af,proper=map(hyp,[LT(W.Z,s),primary(f,p),lead(f,mul(s,s)),LT(p,f)])
    hp,large,_=split(hf,3)
    bad=hyp(LE(twice(s),p))
    def divide(_,ph):
        gh=mod.product_facts(p,h,f,ph,nonzero(large))[1]
        def one(oh):
            c=mod.calc()
            eq0=combine(flip(c.law('*1',p)),c.mul(refl(p),oh),c.match(M(p,h),f,ph))
            return c.finish(reject(H(flip(eq0),proper),LT(p,twice(s))))
        def big(h0):
            info=primary_child(mod,p,f,h,hf,ph,h0)
            below=mod.below(p,h,gh,mod.own(h,p,info))[1]
            def first(_,ep):
                def second(_,bh):
                    def exceeds(t,top,lo):
                        le=hyp(LE(t,s))
                        return prove_by_contra(le.f,lt_le(split(top,3)[2],plus_bounds(le,le)),lo)
                    se=exceeds(e,ep,bad)
                    sb=exceeds(b,bh,le_le(bad,below))
                    z=law(mod.product,p,h,f,e,b,ep,bh,ph)
                    u=law(mod.laws(f,mul(s,s),af)[3],mul(e,b),z)
                    more=lt_trans(D.mul_l(ps,sb),D.mul_lt(se,proj(proj(bh,0),0)))
                    return prove_by_contra(bad.f,more,same_le(flip(u)))
                return get(law(mod.find,h,gh),b,second)
            return get(law(mod.find,p,nonzero(proj(hp,0))),e,first)
        return with_le(use(pa(7,h),gh),big,one)
    result=get(mod.own(f,p,hf),h,divide)
    return gens([s,f,p],intros([ps.f,hf.f,af.f,proper.f],result))


def dyadic_quotient():
    a,b,c=vv(4080,3)
    da,db,ab=map(hyp,[dy(a),dy(b),LE(a,b)])
    def choose(_,prod):
        dc=law(E0.divisor(),b,a,c,db,prod)
        cb=right(prod,D.factor(proj(da,0),c))
        return give(Bex(c,suc(b),AND(dy(c),EQ(mul(a,c),b))),c,under(cb),pair(dc,prod))
    result=get(law(E0.divide(row.half),a,b,ab,da,db),c,choose)
    return gens([a,b],intros([da.f,db.f,ab.f],result))


def prove():
    mod=GainDomain()
    empty,block=split(mod.prior('divisorblock'))
    claim=pack(empty,row_lemma(mod,block),column_lemma(mod),products(mod),same_primary(mod),
               small_prime(mod),dyadic_quotient(),mod.find)
    if '--fast' in sys.argv:return mod.finish(claim)
    all_rules=split(link(list(mod.facts)[2:]),len(mod.facts))
    return apply(mod.finish(claim),*all_rules)


if __name__=='__main__':
    start(sys.argv[2])
    emit_lk.finish(sys.argv[2],prove())
