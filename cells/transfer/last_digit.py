"""Only q trials are needed in the last window. Identify the low digit
of the final word even though its mask acts on the entire window.
"""
from placement import *


class LastDigit:
    def __init__(self,w,q,bits,fits):
        assert not w.post
        self.window,self.q,self.bits,self.fits=w,q,bits,fits
        self.s,self.r=w.s,w.layout.r
        self.top=hyp(w.s.b.place(self.r,q))
        self.low=le_le(w.layout.small,right(w.layout.shape,D.in_sum(w.pitch,self.r)))

    def digit(self,j,y,d):
        t=V(7512)
        w=self.window
        return Ball(t,self.r,iff(w.val(y,w.at(j,t)),self.s.bits.bit(self.q,d,t)))

    def force(self,j,x,m,a,d,y,encoded,placed,fit,match):
        w,s,bits=self.window,self.s,self.bits
        t,p,u=vs(7512,3)
        lt=hyp(LT(t,self.r))
        bound=lt_le(lt,self.low)
        li=lt_le(D.add_l(mul(j,w.pitch),lt),fit)
        inside=together(*w.inside(j,x,a,y,t,bound,li,placed))
        # In the first order position t within the digit reads bit t.
        _,middle,end=w.layout.pieces(t,t)
        first=pack(pa(5,t),lt,pa(5,t),lt,refl(add(t,W.Z)))
        point=ors(first,OR(middle,end))
        index=w.index(a,t,t,bound,point)
        place=Places(s.b,self.q,self.r,self.top)
        def got(lp,data):
            pl,fac=split(data)
            # The search bounds for the bit of a and for the bit of d differ.
            # Both recover the very same power p.
            full=Places(s.b,w.n,w.w,w.top)
            read=full.digits(s.bits,bits,a,p,t,lt_le(lp,self.fits),pl)
            left=together(index,read)
            right0=place.digits(s.bits,bits,d,p,t,lp,pl)
            mask=place.digits(s.bits,bits,m,p,t,lp,pl)
            old=together(reverse(mask),inst(encoded,t,lt))
            def valid(lu,eq):
                rule=use(many(match,(p,lp),(u,lu)),eq)
                raw=together(rearrange(left,right0),together(rule,negated(old)))
                toggle0=swap_last(w.selected(a,t),s.bits.bit(self.q,d,t),-w.val(x,w.at(j,t)),raw)
                return together(inside,toggle0)
            return get(fac,u,valid)
        entry=get(inst(place.factors(),t,lt),p,got)
        return intro_all([(t,self.r)],entry)

    def lemma(self):
        w,s=self.window,self.s
        j,x,m,a,d,y=vs(7515,6)
        fits=hyp(LE(w.at(j,self.r),s.h))
        pair0=self.bits.xor(self.q,m,a,d)
        given0=w.placed(j,w.w,a,x,y)
        digit=self.digit(j,y,d)
        target=Bex(m,self.q,every([(a,self.q),(d,self.q)],IF(pair0,Ball(y,s.X,IF(given0,digit)))))
        pred=lambda t:w.val(x,w.at(j,t))
        sep=s.bits.separate(self.q,self.r,self.top)
        packed=s.encode(self.q,self.r,self.top,sep,pred,*vs(7521,4))
        def ready(lm,proof):
            each=self.force(j,x,m,a,d,y,proj(proof,0),hyp(given0),fits,hyp(pair0))
            all_y=intro_all([(y,s.X)],intro(given0,each))
            return give(target,m,lm,intro_all([(a,self.q),(d,self.q)],intro(pair0,all_y)))
        return close([j,x],[fits],get(packed,m,ready))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n,q=V(7449),V(7525)
    w=Ordered(s,n,False)
    w.unique=w.layout.unique(False)
    last=LastDigit(w,q,Bits(s.b),hyp(LE(q,n)))
    args=[s.h,s.X,n,q,w.layout.r,w.pitch,w.w]
    guards=[last.top,last.fits,w.layout.shape,w.layout.small]
    finish(close(args,guards,last.lemma()))


if __name__=='__main__':prove(*sys.argv[1:])
