"""Short prefix counts. An equality or a change of translation is proved
by bounded induction on the prefix, using only the zero and successor laws.
"""
from leanless.smooth.bits import *


def compose(f,g):
    a,b=split(f)
    c,d=split(g)
    x,y=-D.data(a)[0],-D.data(d)[0]
    return pair(intro(x,use(c,use(a,hyp(x)))),intro(y,use(b,use(d,hyp(y)))))


def inverse(f):return pair(proj(f,1),proj(f,0))


def digit_witness(flag,B,one,pick):
    p=V(776)
    def side(h,k):
        lo=one if k else lt_trans(pa(6),one)
        v=W.O if k else W.Z
        yes=refl(v) if k else absurd(h,hyp(flag),EQ(v,W.O))
        no=absurd(h,hyp(-flag),EQ(v,W.Z)) if k else refl(v)
        val=pair(intro(flag,yes),intro(-flag,no))
        return give(Bex(p,B,value(flag,p)),v,lo,val)
    return get(decide(flag,lambda f:side(f,True),lambda f:side(f,False)),*pick)


class Prefix(Bits):
    def begin(self,counter,M,depth):
        T=self.T
        self.M=M
        self.depth=depth
        self.high=hyp(LT(W.Z,T.h))
        self.wide=hyp(LT(squares(T.h,depth),T.b))
        self.limit=hyp(LE(M,squares(T.h,depth)))
        self.limitB=le_lt(self.limit,self.wide)
        self.conditions.extend([self.high,self.wide,self.limit])
        q=at(counter,*T.pars,M,T.b,T.u,T.r,self.n,self.m)
        small=L(flip(pa(10,squares(T.h,depth))),self.wide)
        # Five row parameters are bound inside the final list of premises.
        c,i,d,l,x=vs(780,5)
        self.table=gens([c,i,d,l,x],apply(at(q,c,i,d,l,x,*([column()] if settings.slots==11 else [])),*T.assumptions,T.one,self.high,small,self.limit))
        self._spec=cache(lambda *row:split(at(self.table,*row),5))
        return self

    def graph(self,row,t,p):
        g=self._spec(*row)[0].f
        _,v,h=W.expr[-g]
        _,z,f=W.expr[-h]
        inner=-W.expr[-f][2]
        return W.sub(W.sub(inner,v,t),z,p)

    def exists(self,row,t):return at(self._spec(*row)[0],t)

    def same(self,row,t,lp,lq,a,b):
        return law(self._spec(*row)[2],t,D.data(lp)[0],lp,D.data(lq)[0],lq,a,b)

    def init0(self,row,lp,p):
        return law(self._spec(*row)[3],D.data(lp)[0],lp,p)

    def tick(self,row,lt,lp,a,lq,b,lr,f):
        t=D.data(lt)[0]
        flag=self.pred(*row,t)
        digit=transfer_bit(inverse(law(self.unpack,*row,t)),f)
        check(value(flag,D.data(lr)[0]),digit)
        return law(self._spec(*row)[4],t,lt,D.data(lp)[0],lp,a,D.data(lq)[0],lq,b,D.data(lr)[0],lr,digit)

    def digit(self,row,t,x,fn):
        return digit_witness(self.bit(*row,t),self.B,self.T.one,(x,fn))

    def tight(self):
        c,i,d,l,x=vs(780,5)
        row=c,i,d,l,x
        t,p,q,r=vs(785,4)
        limit=self.M
        lp=hyp(LT(p,self.B))
        def inv(t):return IF(LE(t,limit),Ball(p,self.B,IF(self.graph(row,t,p),LE(p,t))))
        def make(t,proof):return intro(LE(t,limit),intro_all([(p,self.B)],intro(self.graph(row,t,p),proof)))
        base=make(W.Z,same_le(self.init0(row,lp,hyp(self.graph(row,W.Z,p)))))
        prev=hyp(inv(t))
        bound=hyp(LE(suc(t),limit))
        lt=lt_le(at(D.gt,t),bound)
        head=hyp(self.graph(row,suc(t),p))
        def got(lq,b):
            high=law(prev,weak_lt(lt),q,lq,b)
            def value0(lr,f):
                flag=self.bit(*row,t)
                small=decide(flag,lambda h:same_le(use(proj(f,0),h)),
                             lambda h:left(flip(use(proj(f,1),h)),weak_lt(pa(6))))
                step=self.tick(row,lt,lp,head,lq,b,lr,f)
                return left(flip(step),plus_bounds(high,small))
            return self.digit(row,t,r,value0)
        step=make(suc(t),get(self.exists(row,t),q,got))
        self.bound=gens(row,induction(t,inv(t),base,step))
        return self

    def cap(self,row,t,l,lp,a):
        return law(self.bound,*row,t,l,D.data(lp)[0],lp,a)

    def sum_law(self):
        # If rows x,y agree at each position up to p, the p-prefix totals agree.
        # More generally, if x at offset v agrees with y, subtract the v-prefix.
        row=vs(780,5)
        alt=vs(790,5)
        t,p,q,k,v,b,g,f,w,u,a=vs(800,11)
        B=self.B
        lv=hyp(LT(v,B))
        valid=hyp(LE(add(b,k),self.M))
        small=hyp(LE(k,self.M))
        before=hyp(self.graph(row,b,v))
        condition=hyp(Ball(t,k,iff(self.bit(*row,add(b,t)),self.bit(*alt,t))))
        def paths(t):
            return self.graph(row,add(b,t),p),self.graph(alt,t,q)
        def inv(t):
            return IF(LE(t,k),every([(p,B),(q,B)],chain(*paths(t),EQ(p,add(v,q)))))
        def make(t,proof):
            return intro(LE(t,k),intro_all([(p,B),(q,B)],intros(paths(t),proof)))
        lp,lq=given([LT(p,B),LT(q,B)])
        hp,hq=given(paths(W.Z))
        eq0=self.same(row,b,lp,lv,rw(pa(1,b),lambda j:self.graph(row,j,p),hp),before)
        zero=self.init0(alt,lq,hq)
        start=make(W.Z,combine(eq0,flip(pa(1,v)),lift(flip(zero),lambda j:add(v,j))))
        lt=lt_le(at(D.gt,t),hyp(LE(suc(t),k)))
        ht,kt=given(paths(suc(t)))
        def loop(lg,fg,lf,ff,la,da):
            prev=law(hyp(inv(t)),weak_lt(lt),g,lg,f,lf,fg,ff)
            eq=inst(condition,t,lt)
            d1=transfer_bit(eq,da)
            lt0=lt_le(D.add_l(b,lt),valid)
            top=rw(flip(pa(2,b,t,W.O)),lambda z:self.graph(row,z,p),ht)
            go=self.tick(row,lt0,lp,top,lg,fg,la,da)
            delta=self.tick(alt,lt_le(lt,small),lq,kt,lf,ff,la,d1)
            return combine(go,lift(prev,lambda r:add(r,a)),pa(2,v,f,a),lift(flip(delta),lambda j:add(v,j)))
        next0=get(self.exists(row,add(b,t)),g,lambda lg,fg:
            get(self.exists(alt,t),f,lambda lf,ff:self.digit(row,add(b,t),a,lambda la,da:loop(lg,fg,lf,ff,la,da))))
        result=law(induction(t,inv(t),start,make(suc(t),next0)),k,pa(15,k))
        self.concat=close([*row,*alt,b,k,v],[lv,valid,small,before,condition],result)
        return self


def test(depth):
    start('prefix'+str(depth))
    raw=load_count(depth)
    T=Tape(vs(650,4))
    n,m,M=vs(654,3)
    S=Prefix(T,n,m).widths().from_point().begin(raw,M,depth).tight().sum_law()
    finish(close([*T.pars,n,m,M],[*T.assumptions,*S.conditions,S.dy],pack(S.bound,S.concat)))


if __name__=='__main__':test(int(sys.argv[1]))
