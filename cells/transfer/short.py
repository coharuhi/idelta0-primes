"""Short prefix sums in primitive LK. Each use pastes in the frame proof
with its predicate replaced throughout, including in the induction matrices.
The five output laws account for every reading used by the consumer.
"""
from leanless.smooth.tools import *
from leanless.orbit import packed
from leanless.scale import mul_le, squares
from arithmetic import next_gt


def probe(C,k,x):
    """The operational test on row k. Earlier proofs use a table atom."""
    return getattr(C,'probe',R)(k,x)


def sq(t):return mul(t,t)


def prod(x,*ys):
    for y in ys:x=mul(x,y)
    return x


def claim(vals,p):
    for z,l,g in reversed(vals):p=gen(z,intros([l.f,g.f],p))
    return p


def schema(vals,q):
    for z,l,g in reversed(vals):q=A(z,chain(l.f,g.f,q))
    return q


def take(p,*vals):
    for z,l,g in vals:p=apply(at(p,z),l,g)
    return p


def read(calls,fn,values=()):
    if not calls:return fn(*values)
    (col,t,v),*rest=calls
    return get(at(col.total,t),v,lambda le0,graph:
               read(rest,fn,values+((v,le0,graph),)))


class Prefix:
    def __init__(self,laws,B):
        self.total,self.bound,self.unique,self.base,self.move=split(laws,5)
        self.B=B
        _,self.t,entry=W.expr[-self.total.f]
        _,self.v,part=W.expr[-entry]
        self.raw=-W.expr[-part][2]

    def graph(self,t,v):
        return W.sub(W.sub(self.raw,self.t,t),self.v,v)

    def given(self,t,v):
        return v,hyp(LT(v,self.B)),hyp(self.graph(t,v))

    def zero(self,a):return take(self.base,a)

    def step(self,t,cond,now,before,inc):
        return take(inst(self.move,t,cond),now,before,inc)

    def bound_at(self,t,a):
        return take(at(self.bound,t),a)

    def same(self,t,a,b):
        x,lx,gx=a
        y,ly,gy=b
        return apply(many(at(self.unique,t),(x,lx),(y,ly)),gx,gy)


def bit(f,v):
    return AND(IF(f,EQ(v,W.O)),IF(-f,EQ(v,W.Z)))


def branch(f,yes,no,pr,chosen):
    """Prove (f -> yes) & (~f -> no) from the selected branch."""
    if pr.f==f:
        return pair(intro(f,check(yes,chosen)),intro(-f,absurd(pr,hyp(-f),no)))
    assert pr.f==-f
    return pair(intro(f,absurd(pr,hyp(f),yes)),intro(-f,check(no,chosen)))


class Indicator:
    def __init__(self,C,pred):
        self.C,self.pred,self.cap=C,pred,W.O

    def graph(self,t,v):return bit(self.pred(t),v)

    def value(self,t,p):
        f=self.pred(t)
        x=W.O if p.f==f else W.Z
        return x,self.C.one if p.f==f else self.C.zero,branch(f,EQ(x,W.O),EQ(x,W.Z),p,refl(x))

    def pick(self,t,fn):
        f=self.pred(t)
        def run(p):return fn(self.value(t,p))
        return decide(f,run,run)

    def bound(self,t,a):
        _,_,r=a
        f=self.pred(t)
        g,h=split(r)
        return decide(f,lambda p:left(flip(use(g,p)),pa(15,W.O)),
                        lambda p:left(flip(use(h,p)),pa(5,W.O)))

    def same(self,t,a,b):
        g,h=split(a[2])
        k,l=split(b[2])
        def eq(i,j):return lambda p:trans(use(i,p),flip(use(j,p)))
        return decide(self.pred(t),eq(g,k),eq(h,l))


class Sums:
    """Common short tape. h^16 slots suffice for every length <= H^12."""
    def __init__(self,kit):
        self.kit=kit
        self.X,self.H,self.h,self.B,self.m=vs(1900,5)
        self.codes=self.X  # A larger bound may be needed for long candidates.
        self.norm,self.adj,self.derive=setup_normal()
        with (kit/'frame.lk').open() as fp:
            names=sorted({int(r[2:]) for r in fp if r.startswith('v ')})
        assert len(names)<400
        self.ranks={n:i for i,n in enumerate(names)}

    def shift(self,s):
        return add(self.offset,s) if hasattr(self,'offset') else s

    def edge(self,s,j):return R(self.shift(s),j)

    def below(self):
        y=squares(self.H,2)
        return mul(y,mul(y,y))

    def discharge(self,fn):
        X,H,h,B,m=self.X,self.H,self.h,self.B,self.m
        raw=specialize.copy('capacity',R,directory=self.kit)
        conditions,frame=open_n(at(raw,X,H),3)
        stats('capacity')
        def inside(lh,lb,lm,data):
            ample,base,dy,rk,pos,one,limit,span,under=split(data,9)
            self.one,self.zero=one,lt_trans(pa(6),one)
            self.frame=ample,base,dy,rk,one
            self.h_below_H=lh
            self.pos,self.limit,self.span=pos,limit,span
            self.hp=lt_le(pos,under)
            self.high=[self.hp]
            for i in range(9):self.high.append(product(self.high[-1],self.high[-1]))
            self.slots=pos
            for i in range(4):self.slots=product(self.slots,self.slots)
            power=self.slots
            bound=span
            for i in range(4,9):
                bound=le_le(bound,D.factor(power,squares(h,i)))
                power=product(power,power)
            for i in range(9):under=mul_le(under,under)
            self.room=le_le(bound,under)
            self.caps={W.O:one_le(self.high[-1])}
            proof=pair(one,fn())
            return put(some([(h,H),(B,X),(m,suc(B))],proof.f),
                       [(h,lh),(B,lb),(m,lm)],proof)
        return close([X,H],conditions,wrap_ex(frame,[h,B,m],inside))

    def height(self,bound,e):
        # bound proves cap <= H^(2^e)
        for i in range(e,9):
            bound=le_le(bound,D.factor(self.high[i],squares(self.H,i)))
        self.caps[D.data(bound)[1]]=bound

    def fit(self,cap):
        return le_lt(P.scale(squares(self.h,4),self.caps[cap]),self.limit)

    def small(self,cap):
        return le_lt(D.factor(self.slots,cap),self.fit(cap))

    def sum(self,label,params,leng,weight,level=0):
        """leng proves length <= H^12. No laws for the result are assumed."""
        h,B,X,m=self.h,self.B,self.X,self.m
        def ren(i):
            if i in (240,241,242,280,281,282):return i
            index=5000+400*level+self.ranks[i]
            return getattr(self,'frame_renaming',{}).get(index,index)
        t,v,x,y=[V(ren(i)) for i in (1550,1560,1570,1571)]
        cap=weight.cap
        length=D.data(leng)[1]
        def slot(z):return z,hyp(LT(z,B)),hyp(weight.graph(t,z))
        tv=Bex(v,B,weight.graph(t,v))
        total=gen(t,weight.pick(t,lambda a:give(tv,*a)))
        a,b=slot(x),slot(y)
        bounded=gen(t,intro_all([(x,B)],intro(a[2].f,weight.bound(t,a))))
        single=gen(t,intro_all([(x,B),(y,B)],intros([a[2].f,b[2].f],weight.same(t,a,b))))
        source=specialize.copy('frame',weight.graph,ren,directory=self.kit)
        rule=self.specialize_frame(source,(h,B,X,m,length,cap))
        made=rule(*self.frame,total,bounded,single,self.pos,self.fit(cap),le_le(leng,self.span))
        stats(label)
        return gens(params,made)

    def specialize_frame(self,source,terms):
        instance=at(source,*terms)
        return lambda *guards:apply(instance,*guards)

    def family(self,facts):
        @cache
        def lookup(*args):return Prefix(at(facts,*args),self.B)
        return lookup


def export(proof,kit,path,*,sums=Sums):
    fast=bool(os.environ.get('ORBIT_TOOLS'))
    if fast:packed.install()
    setup(str(path))
    if fast:W.out.name=str(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    C=sums(Path(kit))
    closed=C.discharge(lambda:proof(C))
    assert not W.masks[abs(closed.f)]
    finish(closed)


def induct(limit,x,offset,columns,predicate,start,advance):
    """Induct on x <= limit. Each entry of columns(x) specifies a sum
    and a prefix to read. The assertion compares two arithmetic terms
    for every choice of readings. The result is instantiated at limit.
    """
    now=vs(offset,len(columns(x)))
    old=vs(offset+len(now),len(now))
    def inputs(t):
        result=[c.given(u,v) for (c,u),v in zip(columns(t),now)]
        assert len(result)==len(now)
        return result
    formula=IF(LE(x,limit),schema(inputs(x),predicate(x,*now)))
    def step(t,fn):
        vals=inputs(t)
        return intro(LE(t,limit),claim(vals,fn(vals)))
    base=step(W.Z,start)
    tick=hyp(LE(suc(x),limit))
    lt=lt_le(next_gt(x),tick)
    def successor(fresh):
        def do(*before):
            prev=take(use(hyp(formula),weak_lt(lt)),*before)
            return advance(lt,prev,before,fresh)
        return read([(c,u,v) for (c,u),v in zip(columns(x),old)],do)
    proof=induction(x,formula,base,step(suc(x),successor))
    return use(at(proof,limit),pa(15,limit))


def fold(limit,x,offset,columns,terms,start,advance):
    return induct(limit,x,offset,columns,lambda t,*args:LE(*terms(t,*args)),start,advance)


def replace(values,eqs,terms,p):
    """Transport a relation along one equality in each argument."""
    xs=list(values)
    for k,e in enumerate(eqs):
        assert D.data(e)[0]==xs[k]
        def f(t):return LE(*terms(*(xs[:k]+[t]+xs[k+1:])))
        p=rw(e,f,p)
        xs[k]=D.data(e)[1]
    return p


def affine(C,N,cols,terms,local,offset=4200):
    """Lift a pointwise affine inequality to all N rows.
    local(s,lt,done) supplies the increments and their comparison.
    The first argument of terms counts rows, with unit increment.
    """
    s=V(offset)
    def first(vals):
        zeros=[W.Z]*len(cols)
        p=same_le(C.norm(*terms(W.Z,*zeros)))
        return replace(zeros,[flip(c.zero(a)) for c,a in zip(cols,vals)],lambda *xs:terms(W.Z,*xs),p)
    def step(lt,prev,old,now):
        def done(inc,cmp):
            assert len(inc)==len(cols)
            es=[c.step(s,lt,y,x,d) for c,y,x,d in zip(cols,now,old,inc)]
            val=[D.data(e)[1] for e in es]
            merged=C.adj(plus_bounds(prev,cmp),*terms(suc(s),*val))
            return replace(val,list(map(flip,es)),lambda *xs:terms(suc(s),*xs),merged)
        return local(s,lt,done)
    return fold(N,s,offset+1,lambda u:[(c,u) for c in cols],
                terms,first,step)


def linear(C,N,cols,terms,local):
    return affine(C,N,cols,lambda _t,*xs:terms(*xs),local)
