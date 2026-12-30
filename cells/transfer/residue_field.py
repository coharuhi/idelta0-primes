"""Polynomial residues in characteristic two. Every input is an LK proof."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1]).resolve()/'poly/imports'))
from divtools import *
import field as F


def reduced(f,a,b,z):
    t,q=vv(3840,2)
    return Bex(t,upper(mul(a,b)),AND(polymul(a,b,t),Bex(q,upper(t),qr(f,t,q,z))))


class Residues:
    def __init__(self,mod,f,p):
        self.mod,self.f,self.p=mod,f,p
        self.lead=hyp(lead(f,p))
        self.irr=hyp(irreducible(f))
        self.size=hyp(LT(W.O,p))
        self.bounds={W.Z:lt_trans(pa(6),self.size),W.O:self.size}
        def graph(n,k,x,y,z):
            assert n==p
            return polyadd(x,y,z) if k=='+' else reduced(f,x,y,z)
        F.graph=graph

    def divide(self,x,q,r,fn):
        div=at(law(self.mod.ex,self.f,self.p,self.lead),x)
        return wrap_ex(div,[q,r],fn)

    def unique(self,x,q,r,h,s,lr,ls,g,k):
        hit=law(self.mod.unique,self.f,self.p,x,q,r,h,s,self.lead,lr,ls,g,k)
        return proj(hit,1)

    def total(self,a,b,z):
        c=self.mod.calc()
        p=self.p
        la,lb=hyp(LT(a,p)),hyp(LT(b,p))
        added=self.mod.sumlaws(c,a,b,p)[0]
        low=apply(added,proj(self.lead,0),la,lb)
        u=X(a,b)
        plus0=give(Bex(z,p,polyadd(a,b,z)),c.val(u),low,c.graph(u))
        prod=M(a,b)
        t,q,r=vv(3841,3)
        goal=Bex(z,p,reduced(self.f,a,b,z))
        def witness(lq,lr,g):
            x=c.val(prod)
            part=Bex(t,upper(x),qr(self.f,x,t,r))
            entry=pair(c.graph(prod),give(part,q,lq,g))
            hit=give(reduced(self.f,a,b,r),x,c.bounds[x],entry)
            return give(goal,r,lr,hit)
        times0=self.divide(c.val(prod),q,r,witness)
        return c.finish(pair(plus0,times0))

    def representative(self,c,z):
        return z,W.Z,c.eq(X(M(self.f,W.Z),z),z)

    def read(self,c,a,b,z,record,t,q,fn):
        """Pass the unrestricted polynomial quotient and its equation on."""
        def got(_,body):
            hit,witness=split(body)
            same=c.match(M(a,b),t,hit)
            def quotient(lq,g):
                eq=combine(read_qr(c,self.f,t,q,z,g),flip(same))
                return fn(q,eq)
            return get(witness,q,quotient)
        return get(record,t,got)

    def extend(self,c,records,step,q,link):
        f=self.f
        k,x,y,z=step
        a,i,ea=records[x]
        b,j,eb=records[y]
        if k=='+':
            term,quot=X(a,b),X(i,j)
            rhs=X(X(M(f,i),x),X(M(f,j),y))
            eq=combine(c.add(c.reflex(M(f,quot)),flip(link)),c.eq(X(M(f,quot),X(x,y)),rhs),c.add(ea,eb))
        else:
            term=M(a,b)
            high=X(M(i,X(M(f,j),y)),M(x,j))
            quot=X(high,q)
            rhs=M(X(M(f,i),x),X(M(f,j),y))
            eq=combine(c.eq(X(M(f,quot),z),X(M(f,high),X(M(f,q),z))),
                       c.add(c.reflex(M(f,high)),link),c.eq(X(M(f,high),M(x,y)),rhs),c.mul(ea,eb))
        records[z]=term,quot,eq

    def evaluate(self,free,steps,outputs):
        f,p=self.f,self.p
        c=self.mod.calc(4120)
        bounds=dict(self.bounds)
        for x in [*free,*(s[-1] for s in steps)]:bounds[x]=hyp(LT(x,p))
        records={x:self.representative(c,x) for x in [W.Z,W.O,*free]}
        def finish():
            r,s=outputs
            a,q,qa=records[r]
            b,h,hb=records[s]
            g=put_qr(c,f,a,q,r,qa)
            k=put_qr(c,f,a,h,s,combine(hb,c.eq(b,a)))
            proof=self.unique(c.val(a),c.val(q),r,c.val(h),s,bounds[r],bounds[s],g,k)
            return c.finish(proof)
        def walk(i):
            if i==len(steps):return finish()
            op0,x,y,z=steps[i]
            fact=hyp(F.graph(p,op0,x,y,z))
            def more(q,eq):
                self.extend(c,records,steps[i],q,eq)
                return walk(i+1)
            if op0=='+':return more(W.Z,c.match(X(x,y),z,fact))
            return self.read(c,x,y,z,fact,*vv(3850+2*i,2),more)
        proof=walk(0)
        conditions=[F.graph(p,*step) for step in steps]
        xs=[*free,*(s[-1] for s in steps)]
        return intro_all([(x,p) for x in xs],intros(conditions,proof))

    def remainder_step(self,c,x,w,r,q,s,b,k,y,old,step,div):
        # x*w=f*b+r, w*q=f*k+y, f=r*q+s.
        # Hence x*y=f*(x*k+b*q+1)+s.
        f=self.f
        high=X(M(x,k),M(b,q))
        Q=X(high,W.O)
        low=X(M(x,M(f,k)),M(X(M(f,b),r),q))
        right0=X(M(x,M(f,k)),M(M(x,w),q))
        move=c.add(c.reflex(M(x,M(f,k))),c.mul(old,refl(q)))
        eq=combine(c.eq(X(M(f,Q),s),X(M(f,high),X(f,s))),
                   c.add(c.reflex(M(f,high)),c.add(flip(div),refl(s))),
                   c.eq(X(M(f,high),X(X(M(r,q),s),s)),low),
                   move,c.eq(right0,M(x,X(M(f,k),M(w,q)))),
                   c.mul(refl(x),c.add(c.reflex(M(f,k)),flip(step))),
                   c.eq(M(x,X(M(f,k),X(M(f,k),y))),M(x,y)))
        return Q,eq

    def inverse(self,facts):
        f,p=self.f,self.p
        x,y=F.inputs(2)
        r,w,d,q,s,v,k,z,t,b,u,h=vv(3862,12)
        lx,nz=hyp(LT(x,p)),hyp(-EQ(x,W.Z))
        def choices(r):return Bex(y,p,reduced(f,x,y,r))
        def good(r):return AND(LT(W.Z,r),choices(r))
        nonzero_x=caseZero(x,lambda e:absurd(flip(e),nz,LT(W.Z,x)),lambda pos:pos)
        def product_exists(y,ly):return many(facts['*t'],(x,lx),(y,ly))
        def start(lz,entry):
            same=use(many(facts['*1'],(x,lx),(z,lz)),entry)
            hit=give(choices(z),W.O,self.size,entry)
            return give(Bex(r,p,good(r)),z,lz,pair(H(flip(same),nonzero_x),hit))
        first=get(product_exists(W.O,self.size),z,start)
        least=Least(good).choose(p,first,r)
        floor=proj(self.lead,1)
        def examine(lr,data):
            entry,prior=split(data)
            pr,source=split(entry)
            def divide_r(_,lead_r):
                small=proj(proj(lead_r,1),0)
                def remainder(lq,ls,div):
                    smaller=lt_le(ls,small)
                    def vanishes(zero):
                        c=self.mod.calc(4120)
                        eq=read_qr(c,r,f,q,s,div)
                        ident=combine(c.eq(M(r,q),X(M(r,q),W.Z)),
                                      c.add(c.reflex(M(r,q)),zero),eq)
                        multiple=self.mod.factor_of(r,q,f,output(c,M(r,q),ident),pr)
                        lt=lt_le(lr,proj(floor,0))
                        exclude=inst(proj(self.irr,1),r,lt)
                        def large(big):
                            return absurd(multiple,use(exclude,big),choices(W.O))
                        one=lambda e:rw(flip(e),choices,source)
                        return c.finish(with_le(use(pa(7,r),pr),large,one))
                    def positive(ps):
                        def factor(lw,entry):
                            def prod(_,wq):
                                def divided(lk,ly,step):
                                    def value(lz,hit):
                                        c=self.mod.calc(4120)
                                        def initial(B,old):
                                            def final(J,now):
                                                qr0=read_qr(c,f,v,k,y,step)
                                                lifted=combine(qr0,flip(c.match(M(w,q),v,wq)))
                                                base=read_qr(c,r,f,q,s,div)
                                                Q,eq=self.remainder_step(c,x,w,r,q,s,B,k,y,old,lifted,base)
                                                a=M(x,y)
                                                first=put_qr(c,f,a,Q,s,eq)
                                                other=put_qr(c,f,a,J,z,now)
                                                unique=self.unique(c.val(a),c.val(Q),s,J,z,lt_trans(smaller,lr),lz,first,other)
                                                return c.finish(unique)
                                            return self.read(c,x,y,z,hit,u,h,final)
                                        same=self.read(c,x,w,r,entry,t,b,initial)
                                        pick=give(choices(z),y,ly,hit)
                                        yes=pair(ps,rw(flip(same),choices,pick))
                                        return absurd(yes,inst(prior,s,smaller),choices(W.O))
                                    return get(product_exists(y,ly),z,value)
                                return self.divide(v,k,y,divided)
                            return get(op(self.mod.ops,w,q)[1][0],v,prod)
                        return get(source,w,factor)
                    return caseZero(s,vanishes,positive)
                divided=at(law(self.mod.ex,r,d,lead_r),f)
                return wrap_ex(divided,[q,s],remainder)
            return get(law(self.mod.find,r,pr),d,divide_r)
        return intro_all([(x,p)],intro(nz.f,get(least,r,examine)))

    def laws(self):
        p=self.p
        x,y,z,w=F.inputs(4)
        args=[(x,p),(y,p)]
        total=self.total(x,y,z)
        facts={'size':self.size}
        for i,k in enumerate('+*'):
            facts[k+'t']=intro_all(args,proj(total,i))
            facts[k+'u']=self.evaluate([x,y],[(k,x,y,z),(k,x,y,w)],[z,w])
        for name,(n,l,r) in F.laws().items():
            facts[name]=self.evaluate(F.inputs(n),*F.flatten(l,r))
        facts["inv"]=self.inverse(facts)
        return facts


def prove():
    mod=DivDomain()
    f,p=vv(3860,2)
    field=Residues(mod,f,p)
    facts=field.laws()
    for k,target in F.ax(p).items():
        assert target==facts[k].f,k
    claim=gens([f,p],intros([field.size.f,field.lead.f,field.irr.f],pack(*facts.values())))
    # The operation graph records all dyadic coefficients, even beyond
    # the bound used to construct the sum.
    x,y,z,i=vv(3874,4)
    coeff=op(mod.ops,x,y)[0][1]
    add0,dy0=hyp(polyadd(x,y,z)),hyp(dy(i))
    digit=gens([x,y,z,i],intros([add0.f,dy0.f],law(coeff,z,i,add0,dy0)))
    claim=pair(claim,digit)
    if '--fast' in sys.argv:return mod.finish(claim)
    all_rules=split(link(list(mod.facts)[2:]),len(mod.facts))
    return apply(mod.finish(claim),*all_rules)


if __name__=='__main__':
    start(sys.argv[2])
    emit_lk.finish(sys.argv[2],prove())
