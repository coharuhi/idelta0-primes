"""Identify the tested digit of an ordered word in both numerical orders."""
from last_digit import *
from dyadic import Powers


class LowDigit:
    def __init__(self,last,power):
        self.last,self.power=last,power
        self.s,self.q,self.r,self.bits=last.s,last.q,last.r,last.bits
        self.small=Places(self.s.b,self.q,self.r,last.top)
        self.factors=self.small.factors()

    def remainder(self,w,g,d,i,li):
        # The bit at place p<q is unchanged by adding a multiple of q.
        C=self.s.b
        p,v,u=vs(7890,3)
        shift=mul(g,self.q)
        x=add(shift,d)
        full=Places(C,w.n,w.w,w.top)
        def chosen(lp,data):
            pl,fac=split(data)
            pp=parts(pl,[0,0])
            first=full.digits(self.s.bits,self.bits,x,p,i,lt_le(lp,self.last.fits),pl)
            last=self.small.digits(self.s.bits,self.bits,d,p,i,lp,pl)
            def divide(lv,e):
                even=self.bits.step_factor(self.q,self.power,p,v,lp,lv,e)
                def double(_,eq):
                    rule=trans(flip(e),lift(flip(eq),lambda z:mul(p,z)))
                    big=trans(lift(rule,lambda z:mul(g,z)),
                              C.norm(mul(g,mul(p,twice(u))),mul(p,twice(mul(g,u)))))
                    same=self.bits.even_preserves(d,p,pp,shift,mul(g,u),big)
                    return together(first,together(reverse(same),reverse(last)))
                return get(even,u,double)
            return get(fac,v,divide)
        return get(inst(self.factors,i,li),p,chosen)

    def lemma(self,w):
        j,x,y,g,d=vs(7893,5)
        i=V(7512)
        li=hyp(LT(i,self.r))
        a=add(mul(g,self.q),d)
        ordered=hyp(w.ordered(j,a,x,y))
        place=proj(ordered,0)
        low=lt_le(li,self.last.low)
        if w.post:
            t=add(w.pitch,i)
            bound=H(w.layout.shape,D.add_l(w.pitch,li))
            band=pack(D.in_sum(w.pitch,i),bound,pa(5,i),li,
                      self.s.b.norm(add(t,W.Z),add(i,w.pitch)))
            fst,mid,_=w.layout.pieces(t,i)
            pos=ors(ors(band,mid,False),fst,False)
            read=inst(place,t,bound)
            point=self.s.b.norm(w.at(j,t),w.at(suc(j),i))
            read=rw(point,lambda z:iff(w.val(y,z),w.selected(a,t)),read)
        else:
            t=i
            band=pack(pa(5,i),li,pa(5,i),li,refl(add(i,W.Z)))
            _,mid,end=w.layout.pieces(i,i)
            pos=ors(band,OR(mid,end))
            read=inst(place,t,low)
        order=w.index(a,t,i,low,pos)
        bit=together(read,together(order,self.remainder(w,g,d,i,li)))
        data=intro_all([(i,self.r)],bit)
        result=check(self.last.digit(suc(j) if w.post else j,y,d),data)
        return close([j,x,y,g,d],[ordered],result)


def insert_window(w,separator):
    """Prescribe the numerical mask directly, retaining all outside bits."""
    s=w.s
    j,a,x,y,c=vs(7898,5)
    t,d=vs(7481,2)
    fit=hyp(LE(w.at(j,w.w),s.h))
    def mask(i):return w.active(j,w.w,a,i)
    def keep(i):return AND(-w.contains(j,i),w.val(x,i))
    def pred(i):return OR(mask(i),keep(i))
    word=s.encode(s.X,s.h,s.topX,separator,pred,*vs(7903,4))
    target=Bex(y,s.X,w.ordered(j,a,x,y))
    def written(ly,data):
        encoded=proj(data,0)
        lt=hyp(LT(t,w.w))
        i=w.at(j,t)
        li=lt_le(D.add_l(mul(j,w.pitch),lt),fit)
        on=w.selected(a,t)
        def marked(_,body):
            eq,value=split(body)
            return rw(cancel_left(eq,c,t),lambda r:w.selected(a,r),value)
        yes=get(hyp(mask(i)),c,marked)
        inside=give(w.contains(j,i),t,lt,refl(i))
        no=absurd(inside,proj(hyp(keep(i)),0),on)
        raw=intro(pred(i),cases(hyp(pred(i)),yes,no))
        other=ors(give(mask(i),t,lt,pair(refl(i),hyp(on))),keep(i))
        match=together(inst(encoded,i,li),pair(raw,intro(on,other)))
        away=hyp(-w.contains(j,d))
        def present(lc,hit):return give(-away.f,c,lc,proj(hit,0))
        impossible=absurd(get(hyp(mask(d)),c,present),away,w.val(x,d))
        one=cases(hyp(pred(d)),impossible,proj(hyp(keep(d)),1))
        two=ors(pair(away,hyp(w.val(x,d))),mask(d),False)
        same=pair(intro(pred(d),one),intro(w.val(x,d),two))
        outside=together(inst(encoded,d,hyp(LT(d,s.h))),same)
        rule=pair(intro_all([(t,w.w)],match),intro_all([(d,s.h)],intro(away.f,outside)))
        return give(target,y,ly,rule)
    return close([j,a,x],[fit],get(word,y,written))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n,q=V(7449),V(7525)
    w,r=[Ordered(s,n,b) for b in (False,True)]
    for a in (w,r):a.unique=a.layout.unique(False)
    last=LastDigit(w,q,Bits(s.b),hyp(LE(q,n)))
    power=law(Powers(s.b).least(),last.r,q,last.top)
    low=LowDigit(last,power)
    args=[s.h,s.X,n,q,w.layout.r,w.pitch,w.w]
    guards=[s.topX,last.top,last.fits,w.layout.shape,w.layout.small]
    first,second=low.lemma(w),low.lemma(r)
    insert=insert_window(w,s.bits.separate(s.X,s.h,s.topX))
    finish(close(args,guards,pack(first,second,insert)))


if __name__=='__main__':prove(*sys.argv[1:])
