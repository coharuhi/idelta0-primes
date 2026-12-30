"""Subtract the contribution of the preceding monic band by pointwise comparison."""
from primary_columns import Multiples,label,slot,dy,difference,Book,Applied
from primary_rows import Powers,first_unique
from mask import Initial
from short import *


def block(m,j,top):
    f,i=vs(4280,2)
    facts=[EQ(j,slot(m,f,i)),label(f,i)]
    if top:facts.append(LE(m,f))
    return some([(f,twice(m)),(i,m)],conj(*facts))


class Mass(Multiples):
    def top_counter(self):
        self.big=Indicator(self.C,lambda j:block(self.m,j,True))
        self.top_laws=self.C.sum('primary labels in the top band',[],self.lw,self.big)
        self.top_count=Prefix(self.top_laws,self.C.B)

    def inactive(self,j,miss,A):
        m=self.m
        col=self.hit(m,j)
        t,f,i=vs(4282,3)
        def first(xs):return col.zero(xs[0])
        def advance(lt,prev,old,now):
            entry=self.entry(m,j)
            def got(lf,li,data):
                ji,lab,_=split(data,3)
                return put(block(m,j,False),[(f,lf),(i,li)],pair(ji,lab))
            bad=wrap_ex(hyp(entry.pred(t)),[f,i],got)
            none=prove_by_contra(entry.pred(t),bad,miss)
            step=col.step(t,lt,now[0],old[0],entry.value(t,none))
            return combine(step,pa(1,old[0][0]),prev)
        zero=induct(m,t,4285,lambda t:[(col,t)],lambda t,x:EQ(x,W.Z),first,advance)
        return take(zero,A)

    def small_lead(self,k,d,at_d,double,e,de,less):
        # There is no binary place strictly between d and m=2d.
        r=V(4287)
        def got(_,pl):
            def low(le):return self.g.monotone(r,k,e,d,pl,at_d,le)
            def high(lt):
                step=law(self.g.step,k,d,at_d)
                bound=self.g.monotone(suc(k),r,twice(d),e,step,pl,D.discard(k,r,lt))
                return absurd(less,left(flip(double),bound),LE(e,d))
            return decide(LE(r,k),low,high)
        return get(law(self.places.exponents,e,de),r,got)

    def compare_bands(self,k,d,at_d,double):
        m=self.m
        dd=law(self.power,k,d,at_d)
        dm=right(flip(double),D.in_sum(d,d))
        before=law(self.mass,k,d,dm,at_d)
        after=law(self.mass,suc(k),m,pa(15,m),rw(flip(double),lambda t:self.b.place(suc(k),t),
                                                   law(self.g.step,k,d,at_d)))
        def local(j,lj,done):
            f,i,p,e,c,x,y=vs(4290,7)
            def read_two(A,B):
                def deliver(bit0,le):return done([A,B,self.big.value(j,bit0)],le)
                def weak(high):
                    def choose(bit0):
                        z=self.big.value(j,bit0)[0]
                        return deliver(bit0,le_le(high,D.in_sum(twice(y),z)))
                    return decide(self.big.pred(j),choose,choose)
                def missing(no):
                    zero=self.inactive(j,no,A)
                    return weak(left(flip(zero),pa(5,twice(y))))
                def found(lf,li,data):
                    ji,lab=split(data)
                    args=(j,f,i)
                    tests=(lf,li,ji,lab)
                    def large(ge):
                        ht=pack(self.dm,ge,lf)
                        proof=law(self.multiples,*args,m,W.O,m,*tests,ht,Powers(self.b).unit(),
                                  pa(10,m),pa(15,m),self.dm)
                        one=take(proof,A)
                        flag=put(self.big.pred(j),[(f,lf),(i,li)],pack(ji,lab,ge))
                        bound=right(pa(3,W.O,twice(y)),D.in_sum(W.O,twice(y)))
                        return deliver(flag,left(flip(one),bound))
                    def small(lt):
                        def factor(_,record):
                            primary=proj(record,0)
                            positive=lt_trans(pa(6),split(primary,3)[1])
                            def locate(_,hf):
                                de,ef,_=split(hf,3)
                                ed=self.small_lead(k,d,at_d,double,e,de,le_lt(ef,lt))
                                def quotient(_,pair0):
                                    dc,prod=split(pair0)
                                    first=law(self.multiples,*args,e,c,d,*tests,hf,dc,prod,dm,dd)
                                    dv=law(Powers(self.b).twice_dy(),c,dc)
                                    match=combine(pa(14,e,c,c),lift(prod,twice),flip(double))
                                    last=law(self.multiples,*args,e,twice(c),m,*tests,hf,dv,match,pa(15,m),self.dm)
                                    eq=trans(take(last,A),lift(flip(take(first,B)),twice))
                                    return weak(same_le(eq))
                                return get(law(self.quotient,e,d,de,dd,ed),c,quotient)
                            return get(law(self.leading,f,positive),e,locate)
                        return get(lab,p,factor)
                    return decide(LE(m,f),large,small)
                return decide(block(m,j,False),lambda h:wrap_ex(h,[f,i],found),missing)
            return read([(self.hit(m,j),m,x),(self.hit(d,j),d,y)],read_two)
        high,low=self.total(m,m),self.total(d,d)
        compare=linear(self.C,self.width,[high,low,self.top_count],
                       lambda x,y,z:(x,add(twice(y),z)),local)
        x,y,z=vs(4297,3)
        top=self.top_count.given(self.width,z)
        def final(A,B):
            upper=take(compare,A,B,top)
            whole=take(after,A)
            small=take(before,B)
            bound=right(lift(small,lambda v:add(twice(v),z)),left(whole,upper))
            changed=left(lift(double,lambda v:mul(v,suc(k))),bound)
            enough=P.cancel(changed,twice(d),z,twice(mul(d,k)))
            return left(flip(double),enough)
        return claim([top],read([(high,self.width,x),(low,self.width,y)],final))

    def lower_bound(self):
        v,m=self.v,self.m
        k,d=vs(4300,2)
        def zero(eq):
            at_zero=rw(flip(eq),lambda n:self.b.place(n,m),self.top)
            one=first_unique(m,W.O,at_zero,self.g.unit)
            return absurd(next_gt(W.O),right(one,self.two),self.lower_goal())
        def positive(pv):
            def step(i,eq):
                successor=trans(pa(3,i,W.O),eq)
                here=rw(flip(successor),lambda n:self.b.place(n,m),self.top)
                return get(law(self.b.prev,i,m,here),d,lambda _,body:self.compare_bands(i,d,*split(body)))
            return difference(one_le(pv),k,step)
        return caseZero(v,zero,positive)

    def lower_goal(self):
        z=V(4299)
        return schema([self.top_count.given(self.width,z)],LE(self.m,z))

    def count_top(self):
        self.bands_total()
        self.multiples=self.exact_column()
        self.top_counter()
        self.many=check(self.lower_goal(),self.lower_bound())
        stats('at least m primary labels in the top band')


def demo(C):
    b=Book(C.kit/'capacity.lk')
    v=V(4180)
    m=sq(sq(C.H))
    two,top=given([LE(twice(W.O),m),b.place(v,m)])
    t=Mass(C,b,v,two,top)
    t.count_top()
    return close([v],[two,top],pair(t.top_laws,t.many))


if __name__=='__main__':export(demo,*sys.argv[1:],sums=Applied)
