"""Turn full-window toggles into tests in numerical mask order.
For each fixed source word one XOR translation works for every mask.
"""
from layout import *


class Ordered(Windows):
    def __init__(self,s,n,post):
        super().__init__(s,n)
        self.layout=Layout(s.b,post)
        self.post=post
        self.w=self.layout.w
        self.top=hyp(s.b.place(self.w,n))

    def selected(self,a,t):
        b=V(7474)
        return Bex(b,self.w,AND(self.layout.position(t,b),self.s.bits.bit(self.n,a,b)))

    def prepare(self,bits,translate,separate):
        self.bits,self.translate,self.separate=bits,translate,separate
        self.total,self.unique,_,self.inverse=split(self.layout.laws(),4)

    def val(self,x,d):return self.s.bits.bit(self.s.X,x,d)

    def index(self,a,t,b,lb,pos):
        """Read the unique numerical position corresponding to t."""
        c=V(7475)
        def bit(z):return self.s.bits.bit(self.n,a,z)
        read=self.selected(a,t)
        def known(_,data):
            point,value=split(data)
            same=law(self.unique,t,c,b,point,pos)
            return rw(same,bit,value)
        other=give(read,b,lb,pair(pos,hyp(bit(b))))
        return pair(intro(read,get(hyp(read),c,known)),intro(bit(b),other))

    def center_bit(self,j,x,b):
        t=V(7476)
        return Bex(t,self.w,AND(self.layout.position(t,b),self.val(x,self.at(j,t))))

    def original(self,j,x,b,t,lt,pos):
        c=V(7477)
        def bit(z):return self.val(x,self.at(j,z))
        test=self.center_bit(j,x,b)
        def reduce(_,data):
            point,value=split(data)
            same=law(self.inverse,b,c,t,point,pos)
            return rw(same,bit,value)
        other=give(test,t,lt,pair(pos,hyp(bit(t))))
        return pair(intro(test,get(hyp(test),c,reduce)),intro(bit(t),other))

    def change(self,j,x,m,a,b,encoded,match):
        """Bit b[t] is the exclusive or of a[t] and the old window bit."""
        t,c=vs(7478,2)
        lt=hyp(LT(t,self.w))
        u,v=(b,a) if self.post else (a,b)
        translated=law(self.translate,m,u,v,match)
        def mapped(lc,pos):
            i=self.index(u,t,c,lc,pos)
            k=self.index(v,t,c,lc,pos)
            read=together(inst(encoded,c,lc),self.original(j,x,c,t,lt,pos))
            term=together(inst(translated,c,lc),negated(read))
            raw=together(rearrange(i,k),term)
            A,B=self.selected(a,t),self.selected(b,t)
            if self.post:
                converse=pair(intro(iff(A,B),reverse(hyp(iff(A,B)))),
                              intro(iff(B,A),reverse(hyp(iff(B,A)))))
                raw=together(converse,raw)
            return swap_last(A,B,-self.val(x,self.at(j,t)),raw)
        return intro_all([(t,self.w)],get(inst(self.total,t,lt),c,mapped))

    def contains(self,j,d):
        t=V(7480)
        return Bex(t,self.w,EQ(self.at(j,t),d))

    def ordered(self,j,b,x,y):
        t,d=vs(7481,2)
        inside=Ball(t,self.w,iff(self.val(y,self.at(j,t)),self.selected(b,t)))
        outside=Ball(d,self.s.h,IF(-self.contains(j,d),iff(self.val(y,d),self.val(x,d))))
        return AND(inside,outside)

    def inside(self,j,x,a,y,t,lt,li,placed):
        c=V(7483)
        i=self.at(j,t)
        on=self.active(j,self.w,a,i)
        def yes(_,data):
            same,hit=split(data)
            return rw(cancel_left(same,c,t),lambda r:self.selected(a,r),hit)
        flag=self.selected(a,t)
        flip0=give(on,t,lt,pair(refl(i),hyp(flag)))
        which=pair(intro(on,get(hyp(on),c,yes)),intro(flag,flip0))
        action=rearrange(which,reflect(-self.val(x,i)))
        return inst(placed,i,li),action

    def filled(self,j,x,a,b,y,fit,placed,change):
        t,d,c=vs(7481,3)
        lt=hyp(LT(t,self.w))
        li=lt_le(D.add_l(mul(j,self.pitch),lt),fit)
        word,action=self.inside(j,x,a,y,t,lt,li,placed)
        piece=together(word,together(action,inst(change,t,lt)))
        away=hyp(-self.contains(j,d))
        actual=self.active(j,self.w,a,d)
        def occurred(lc,data):return give(-away.f,c,lc,proj(data,0))
        off=prove_by_contra(actual,get(hyp(actual),c,occurred),away)
        old=together(inst(placed,d,hyp(LT(d,self.s.h))),toggle_known(actual,self.val(x,d),off))
        return pair(intro_all([(t,self.w)],piece),intro_all([(d,self.s.h)],intro(away.f,old)))

    def exists(self,sep):
        """Total placement, used to go from the ordered test to a sample."""
        s=self.s
        j,a,x,y=vs(7484,4)
        def pred(d):return toggle(self.active(j,self.w,a,d),self.val(x,d))
        encoded=s.encode(s.X,s.h,s.topX,sep,pred,*vs(7488,4))
        d=V(7433)
        target=Bex(y,s.X,self.placed(j,self.w,a,x,y))
        def ready(ly,data):
            known=inst(proj(data,0),d,hyp(LT(d,s.h)))
            return give(target,y,ly,intro_all([(d,s.h)],known))
        return gens([j,a,x],get(encoded,y,ready))

    def lemma(self):
        s=self.s
        j,x,m,a,b,y=vs(7492,6)
        n=self.n
        fit=hyp(LE(self.at(j,self.w),s.h))
        xor=self.bits.xor(n,m,b,a) if self.post else self.bits.xor(n,m,a,b)
        filled=self.placed(j,self.w,a,x,y)
        result=Ball(y,s.X,IF(filled,self.ordered(j,b,x,y)))
        target=Bex(m,n,every([(a,n),(b,n)],IF(xor,result)))
        pred=lambda c:self.center_bit(j,x,c)
        center=s.encode(n,self.w,self.top,self.separate,pred,*vs(7498,4))
        def got(lm,proof):
            change=self.change(j,x,m,a,b,proj(proof,0),hyp(xor))
            done=self.filled(j,x,a,b,y,fit,hyp(filled),change)
            all_y=intro_all([(y,s.X)],intro(filled,done))
            return give(target,m,lm,intro_all([(a,n),(b,n)],intro(xor,all_y)))
        return close([j,x],[fit],get(center,m,got))


def prepare(windows,bits):
    w=windows[0]
    s=w.s
    translation=Places(s.b,w.n,w.w,w.top).translate(s.bits,bits)
    sep=s.bits.separate(w.n,w.w,w.top)
    for v in windows:v.prepare(bits,translation,sep)
    return [v.lemma() for v in windows],windows[1].exists(s.bits.separate(s.X,s.h,s.topX))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n=V(7449)
    l,r=[Ordered(s,n,b) for b in (False,True)]
    args=[s.h,s.X,n,l.layout.r,l.pitch,l.w]
    guards=[s.topX,l.top,l.layout.shape,l.layout.small]
    (low,high),exists=prepare([l,r],Bits(s.b))
    finish(close(args,guards,pack(low,high,exists)))


if __name__=='__main__':prove(*sys.argv[1:])
