"""Count the multiples of one primary polynomial in a band of monic codes."""
from primary_bands import BandTotals,Book,Applied
from primary_rows import label,slot,leading,product_code,divides,dy,difference
from labels import Labels
from mask import Initial
from bias import compare_rows
from short import *


class Tags(Labels):
    """A bounded relation with a fresh label for each counted source."""
    def __init__(self,C,title,tag):
        self.C,self.tag=C,tag
        a=V(4240)
        self.lookup=C.family(C.sum(title,[a],pa(15,C.below()),self.indicator(W.Z,a)))

    def occ(self,_,a):return self.lookup(a)

    def used(self,_,a,x):
        r=V(4241)
        return Bex(r,a,self.tag(r,x))

    def fresh(self,i,N,y,ly,p,unique):
        r,u=vs(4242,2)
        goal=Bex(u,N,AND(self.tag(i,u),-self.used(W.Z,i,u)))
        previous=self.used(W.Z,i,y)
        def found(lr,old):
            same=unique(r,old)
            return L(same,lr)
        earlier=get(hyp(previous),r,found)
        return give(goal,y,ly,pair(p,prove_by_contra(previous,earlier,pa(15,i))))


def tail_of(d,x,top,r,fn):
    _,lo,hi=split(top,3)
    def shift(t,eq):
        small=L(flip(eq),hi)
        lt=prove_by_contra(LE(d,t),small,D.plus_l(d,hyp(LE(d,t))))
        return fn(t,lt,eq)
    return difference(lo,r,shift)


class Multiples(BandTotals):
    def exact_column(self):
        C,m=self.C,self.m
        j,f,i,e,c,d,s,t,x,q,r=vs(4250,11)
        lf,li,ji,lab,hf,dc,match,dm=given([
            LT(f,twice(m)),LT(i,m),EQ(j,slot(m,f,i)),label(f,i),leading(f,e),
            dy(c),EQ(mul(e,c),d),LE(d,m)])
        pf=lt_le(parts(hf,[0,0]),split(hf,3)[1])
        cm=le_le(right(match,D.factor(parts(hf,[0,0]),c)),dm)
        active=law(self.column,m,j,f,i,self.pm,lf,li,ji,lab)
        image,preimage=split(law(self.bands,f,e,c,d,hf,dc,match))
        dd=hyp(dy(d))
        def graph(s,t):return product_code(f,add(c,t),add(d,s))
        def tag(s,t):return AND(divides(f,add(d,s)),graph(s,t))
        upper=Tags(C,'monic quotients already used',tag)
        lower=Tags(C,'monic multiples already used',lambda t,s:tag(s,t))
        col=Initial(self.hit(d,j),dm)
        hit=self.entry(d,j)

        # Each marked multiple has a quotient in [c,2c).
        ls,marked=given([LT(s,d),hit.pred(s)])
        gx=add(d,s)
        div=use(proj(at(active,gx),0),marked)
        hd=pack(dd,D.in_sum(d,s),D.add_l(d,ls))
        def choose(_,data):
            hq,prod=split(data)
            def witness(t,lt,eq):
                z=rw(flip(eq),lambda v:product_code(f,v,gx),prod)
                def unique(r,old):
                    same=law(self.unique,f,add(c,t),add(d,r),gx,proj(old,1),z)
                    return cancel_left(same,r,s)
                return upper.fresh(s,c,t,lt,pair(div,z),unique)
            return tail_of(c,q,hq,r,witness)
        above=get(law(preimage,gx,hd,div),q,choose)
        labels=intro_all([(s,d)],intro(marked.f,above))
        high=upper.bound(W.Z,c,le_le(cm,self.lm),d,col,hit,labels)

        # Conversely every quotient gives a marked multiple. Cancellation
        # makes its label fresh, and every occupied label counts as a hit.
        lt=hyp(LT(t,c))
        qt=add(c,t)
        hc=pack(dc,D.in_sum(c,t),D.add_l(c,lt))
        def multiply(_,data):
            hx,div,prod=split(data,3)
            def witness(s,ls,eq):
                z=rw(flip(eq),lambda v:product_code(f,qt,v),prod)
                marked=rw(flip(eq),lambda v:divides(f,v),div)
                def unique(r,old):
                    same=law(self.cancel,f,add(c,r),qt,add(d,s),pf,proj(old,1),z)
                    return cancel_left(same,r,t)
                return lower.fresh(t,d,s,ls,pair(marked,z),unique)
            return tail_of(d,x,hx,r,witness)
        below=get(law(image,qt,hc),x,multiply)
        slots=intro_all([(t,c)],below)
        length=le_le(dm,self.lm)
        enough=lower.lower(W.Z,d,length,c,slots)
        seen=lower.indicator(W.Z,c)
        def actual(_,data):return use(proj(at(active,gx),1),proj(data,0))
        point=intro_all([(s,d)],intro(seen.pred(s),get(hyp(seen.pred(s)),t,actual)))
        occ=Initial(lower.lookup(c),length)
        compare=compare_rows(C,d,(occ,seen),(col,hit),point)
        value=col.given(d,V(4261))
        def finish(y):
            low=le_le(take(enough,y),take(compare,y,value))
            return D.anti(take(high,value),low)
        result=claim([value],read([(occ,d,V(4262))],finish))
        return close([j,f,i,e,c,d],[lf,li,ji,lab,hf,dc,match,dm,dd],result)

    def columns(self):
        self.arithmetic()
        self.matrix()
        self.multiples=self.exact_column()
        stats('each active column has exactly the monic quotient count')


def demo(C):
    b=Book(C.kit/'capacity.lk')
    v=V(4180)
    m=sq(sq(C.H))
    two,top=given([LE(twice(W.O),m),b.place(v,m)])
    t=Multiples(C,b,v,two,top)
    t.columns()
    return close([v],[two,top],pair(t.hit_laws,t.multiples))


if __name__=='__main__':export(demo,*sys.argv[1:],sums=Applied)
