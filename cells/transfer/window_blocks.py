"""An ordered merge preserves the parent block. Its first order also
specifies the child by the second-lowest numerical digit.
"""
from index_word import *
from place_shift import Append
from types import SimpleNamespace


class WindowBlocks(Blocks):
    def __init__(self,w,v,bits,J,Q,top,last,power,headroom,products):
        super().__init__(w,bits,J,Q,top)
        self.other,self.last,self.q=v,last,last.q
        self.room=headroom
        self.low=LowDigit(last,power)
        shift=Append(self.C,self.q,self.r,last.top,bits,products)
        self.mask_shift=shift.lemma(w.n,w.w,w.top,self.s.bits)
        self.high_shift=shift.lemma(Q,mul(J,self.r),top,self.s.bits)

    def at_second(self,j,x,y,u,c,d,ld,word):
        w,r=self.w,self.r
        a=V(7701)
        la=hyp(LT(a,r))
        t=add(w.pitch,a)
        n=add(r,a)
        lt=H(w.layout.shape,D.add_l(w.pitch,la))
        ln=lt_le(D.add_l(r,la),right(w.layout.shape,D.add_r(w.layout.small,r)))
        band=pack(D.in_sum(w.pitch,a),lt,D.in_sum(r,a),D.add_l(r,la),
                  self.C.norm(add(t,r),add(n,w.pitch)))
        first,middle,_=w.layout.pieces(t,n)
        position=ors(ors(band,middle,False),first,False)
        g=add(mul(u,self.q),c)
        value=add(mul(g,self.q),d)
        eq=self.C.norm(w.at(j,t),w.at(suc(add(j,W.Z)),a))
        placed=inst(proj(word,0),t,lt)
        entry=rw(eq,lambda z:iff(w.val(y,z),w.selected(value,t)),placed)
        index=w.index(value,t,n,ln,position)
        high=law(self.mask_shift,g,d,a,ld,ln)
        digit=self.low.remainder(w,u,c,a,la)
        return together(entry,together(index,together(high,digit)))

    def parent(self,post):
        w=self.other if post else self.w
        j,x,y,b,z=vs(7990,5)
        i,a=V(7702),V(7701)
        word,block=given([w.ordered(j,z,x,y),self.block(suc(j),x,b)])
        current=add(suc(j),i)
        li,valid,la=given([LT(i,self.J),LT(current,self.J),LT(a,self.r)])
        high=inst(use(inst(block,i,li),valid),a,la)
        at0=w.at(suc(current),a)
        end=w.at(j,w.w)
        lower=self.C.derive(end,at0,same_le(flip(w.layout.shape)),w.layout.small,
                            pa(5,mul(i,w.pitch)),pa(5,a))
        t=V(7995)
        def inside(lt,eq):return L(eq,D.add_l(mul(j,w.pitch),lt))
        found=w.contains(j,at0)
        away=prove_by_contra(found,get(hyp(found),t,inside),lower)
        before=P.scale(w.pitch,D.discard(current,self.J,valid))
        bound=self.C.adj(before,mul(suc(current),w.pitch),mul(self.J,w.pitch))
        fit=le_le(plus_bounds(bound,self.last.low),self.room)
        small=lt_le(D.add_l(mul(suc(current),w.pitch),la),fit)
        same=use(inst(proj(word,1),at0,small),away)
        rule=together(high,reverse(same))
        hit=intro_all([(i,self.J)],intro(valid.f,intro_all([(a,self.r)],rule)))
        return close([j,x,y,b,z],[word,block],check(self.block(suc(j),y,b),hit))

    def children(self,parent):
        j,x,y,b,u,c,d=vs(7996,7)
        i,a,v=V(7702),V(7701),V(8003)
        w,r,q=self.w,self.r,self.q
        index=add(mul(add(mul(u,q),c),q),d)
        child=add(mul(b,q),c)
        fit,lc,ld,word,block=given([LE(q,self.Q),LT(c,q),LT(d,q),w.ordered(j,index,x,y),
                                   self.block(suc(j),x,b)])
        copied=law(parent,j,x,y,b,index,word,block)
        li,valid,la=given([LT(i,self.J),LT(add(j,i),self.J),LT(a,r)])
        def target(k):
            return iff(self.bit(self.Q,child,self.index(k,a)),self.value(j,y,k,a))
        def zero(e):
            seen=self.at_second(j,x,y,u,c,d,ld,word)
            top=SimpleNamespace(n=self.Q,w=mul(self.J,r),top=self.full.top)
            small=LowDigit(SimpleNamespace(s=self.s,q=q,r=r,bits=self.bits,
                                           top=self.last.top,fits=fit),self.low.power)
            raw=small.remainder(top,b,c,a,la)
            eq=self.C.norm(a,self.index(W.Z,a))
            first=rw(eq,lambda n:iff(self.bit(self.Q,child,n),self.bit(q,c,a)),raw)
            rule=together(first,reverse(seen))
            return rw(e,target,rule)
        def later(pi):
            def step(k,e):
                eq=trans(self.C.norm(suc(k),add(W.O,k)),e)
                start=add(suc(j),k)
                point=trans(self.C.norm(start,add(j,suc(k))),lift(eq,lambda z:add(j,z)))
                use0=L(flip(point),valid)
                small=le_lt(right(pa(3,k,suc(j)),D.in_sum(k,suc(j))),use0)
                data=inst(use(inst(copied,k,small),use0),a,la)
                n=self.index(k,a)
                align=trans(self.C.norm(add(r,n),self.index(suc(k),a)),
                            lift(eq,lambda z:self.index(z,a)))
                room=L(flip(align),self.offset(i,self.J,a,li,la))
                raw=law(self.high_shift,b,c,n,lc,room)
                shifted=rw(align,lambda z:iff(self.bit(self.Q,child,z),self.bit(self.Q,b,n)),raw)
                same=rw(point,lambda z:iff(self.bit(self.Q,b,n),w.val(y,w.at(suc(z),a))),data)
                return together(shifted,same)
            return gap_above(one_le(pi),v,step)
        bit=caseZero(i,zero,later)
        proof=intro_all([(i,self.J)],intro(valid.f,intro_all([(a,r)],bit)))
        return close([j,x,y,b,u,c,d],[fit,lc,ld,word,block],check(self.block(j,y,child),proof))

    def rules(self):
        old=self.parent(False)
        return self.children(old),self.parent(True)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n,q=V(7449),V(7525)
    w,v=[Ordered(s,n,b) for b in (False,True)]
    w.unique=w.layout.unique(False)
    bits=Bits(s.b)
    last=LastDigit(w,q,bits,hyp(LE(q,n)))
    power=law(Powers(s.b).least(),last.r,q,last.top)
    J,Q=V(4902),V(7664)
    top=hyp(s.b.place(mul(J,w.layout.r),Q))
    room=hyp(LE(w.at(J,w.w),s.h))
    block=WindowBlocks(w,v,bits,J,Q,top,last,power,room,PlaceProducts(s.b))
    args=[s.h,s.X,n,q,J,Q,w.layout.r,w.pitch,w.w]
    guards=[last.top,last.fits,w.top,w.layout.shape,w.layout.small,top,room]
    finish(close(args,guards,pair(*block.rules())))


if __name__=='__main__':prove(*sys.argv[1:])
