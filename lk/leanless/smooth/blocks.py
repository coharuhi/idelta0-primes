"""Rotation and block addition for the very same arithmetic prefix graph."""
from leanless.smooth.prefix import *


class Blocks(Prefix):
    def done(self,c,i,d,l,x,p):return self.graph((c,i,d,l,x),d,p)

    def rotation(self):
        n,B=self.n,self.B
        c,i,d,l,x,t,y,p,q,z,g=vs(820,11)
        e=V(800)
        src=[c,i,d,l,add(x,t)]
        dst=[c,i,d,l,add(x,y)]
        valid,lim,rt,lp,f=hs=given([self.valid(c,i,d),LE(d,self.M),red(n,t,y),LT(p,B),self.done(*src,p)])
        le=hyp(LT(e,d))
        def coincide(lz,data):
            hit=proj(data,0)
            a0=law(self.point,*src,e,z,valid,le,lz,hit)
            a1=law(self.point,*dst,e,z,valid,le,lz,hit)
            def loc(j):return add(add(x,j),z)
            def loc0(j):return add(add(x,z),j)
            def pp(a,b):return iff(pulse(n,l,a),pulse(n,l,b))
            shift=law(self.shift,l,t,y,add(x,z),rt)
            first=rw(self.norm(loc0(t),loc(t)),lambda j:pp(j,loc0(y)),shift)
            same=rw(self.norm(loc0(y),loc(y)),lambda j:pp(loc(t),j),first)
            return compose(compose(a0,same),inverse(a1))
        bits=intro_all([(e,d)],get(inst(valid,e,le),z,coincide))
        before=rw(flip(eq0(d)),lambda k:self.graph(src,k,p),f)
        def initial(lg,head):
            zero=self.init0(src,lg,head)
            def total(lq,b):
                align=rw(flip(eq0(e)),lambda j:iff(self.bit(*src,j),self.bit(*dst,e)),
                         inst(bits,e,le))
                query=intro_all([(e,d)],align)
                eq=law(self.concat,*src,*dst,W.Z,d,g,lg,left(flip(eq0(d)),lim),lim,head,query,p,lp,q,lq,before,b)
                found=combine(eq,lift(zero,lambda s:add(s,q)),eq0(q))
                return rw(flip(found),lambda r:self.done(*dst,r),b)
            return get(self.exists(dst,d),q,total)
        forward=get(self.exists(src,W.Z),g,initial)
        # Reversibility also follows from totality and uniqueness of both graphs.
        def reverse(lq,h):
            trans0=gen(p,close([],[lp,f],forward))
            src0=law(trans0,q,lq,h)
            other=hyp(self.done(*dst,p))
            eq=self.same(dst,d,lq,lp,src0,other)
            return rw(eq,lambda r:self.done(*src,r),h)
        back=get(self.exists(src,d),q,reverse)
        pair0=pair(intro(f.f,forward),intro(self.done(*dst,p),back))
        self.rotate=close([c,i,d,l,x,t,y,p],hs[:4],pair0)
        return self

    def append_law(self):
        n,m,B=self.n,self.m,self.B
        c,i,d,l,x,s,u,y,t,p,a,b,z,r=vs(840,14)
        e=V(800)
        N=mul(m,d)
        v=mul(d,u)
        src=[t,suc(i),N,l,x]
        dst=[c,i,d,l,add(x,y)]
        lc,ls,lt,fit,pd,ld,ln,ext,prior=hs=given([LT(c,self.size),LT(s,self.size),LT(t,self.size),
            self.fits(i),LT(W.Z,d),LT(d,B),LT(N,B),self.ext(c,s,i,t),self.valid(c,i,d)])
        lu,ly,read,cap=extra=given([LT(u,m),LT(y,B),self.data(s,u,y),LE(N,self.M)])
        lp,la,lb,at0,total,at1=points=given([LT(p,B),LT(a,B),LT(b,B),self.graph(src,v,p),
                    self.done(*dst,a),self.graph(src,mul(d,suc(u)),b)])
        future=law(self.future,c,i,d,s,t,*hs)
        le=hyp(LT(e,d))
        k=add(v,e)
        lk=H(pa(12,d,m),pair_bound(d,u,e,m,pd,lu,le))
        def column(lz,g):
            hit=proj(g,0)
            def turn(lr,rot):
                now=law(self.translate,c,i,d,s,t,u,e,y,z,r,*hs,lu,le,ly,read,lz,lr,hit,rot)
                a0=law(self.point,*src,k,r,future,lk,lr,now)
                a1=law(self.point,*dst,e,z,prior,le,lz,hit)
                swap=self.norm(add(x,add(z,y)),add(add(x,y),z))
                eq=law(self.shift,l,add(z,y),r,x,rot)
                same=rw(swap,lambda j:iff(pulse(n,l,j),pulse(n,l,add(x,r))),eq)
                return compose(a0,inverse(compose(a1,same)))
            return get(law(self.rm,n,add(z,y),self.pn),r,turn)
        agree=intro_all([(e,d)],get(inst(prior,e,le),z,column))
        base=le_le(D.factor(self.pm,d),cap)
        high=le_le(right(pa(12,d,m),D.times_l(pd,lt0(lu))),cap)
        carry=self.norm(mul(d,suc(u)),add(v,d))
        offset=left(carry,high)
        end=rw(carry,lambda j:self.graph(src,j,b),at1)
        final=law(self.concat,*src,*dst,v,d,p,lp,offset,base,at0,agree,b,lb,a,la,end,total)
        self.block=close([c,i,d,l,x,s,u,y,t,p,a,b],[*hs,*extra,*points],final)
        return self


def make(T,n,m,M,raw,depth,cls=Blocks):
    S=cls(T,n,m).proof().initial().append().restrict().next().widths().from_point()
    S.begin(raw,M,depth).tight().sum_law().rotation().append_law()
    return S


def test(depth):
    raw=build_count('blocks',depth)
    T=Tape(vs(650,4))
    n,m,M=vs(654,3)
    S=make(T,n,m,M,raw,depth)
    finish(close([*T.pars,n,m,M],[*T.assumptions,*S.conditions,S.dy],pack(S.available,S.init,S.future,S.bound,S.rotate,S.block)))


if __name__=='__main__':test(int(sys.argv[1]))
