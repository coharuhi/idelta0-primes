"""An interval is a progression. The group has n elements. The label
l(n+1)+a picks starting point l, width a. Zero widths have empty rows.
"""
from leanless.smooth.trace import *
from leanless.smooth.counter import unpack_args,pack_args
from leanless.cyclic import iff,row
from leanless.widths import dy
from leanless.tower import let
from leanless.scale import squares


from leanless.smooth import counter as settings

def column():
    if settings.slots==10:return W.Z
    return V(610) if settings.internal else V(4031)


def label(n,l,a):return code(suc(n),l,a)
def count_labels(n):return mul(suc(n),n)


def source(n,l,a,t):
    from divisors import dvd
    u,v=vs(2281,2)
    k=V(2280)
    shape=conj(LT(W.Z,u),dvd(u,n),EQ(a,mul(u,v)),
                  Ball(k,suc(n),IF(AND(dvd(k,n),dvd(k,a)),LE(k,u))))
    return some([(u,suc(a)),(v,suc(a))],AND(shape,row(l,v,u,t,column())))


def pulse(n,j,t):
    l,a=vs(670,2)
    return some([(l,n),(a,suc(n))],conj(EQ(j,label(n,l,a)),LT(W.Z,a),source(n,l,a,t)))


def equivalence(f,a,b,fw,bw):
    return check(iff(a,b),pair(intro(a,fw(hyp(a))),intro(b,bw(hyp(b)))))


def value(p,v):return AND(IF(p,EQ(v,W.O)),IF(-p,EQ(v,W.Z)))


def pull_both(eq,p):
    return pair(trans(eq,p),flip(eq))


def transfer_bit(eq,p):
    yes,no=split(eq)
    a,b=D.data(yes)
    return pair(intro(b,use(proj(p,0),use(no,hyp(b)))),
                intro(-b,use(proj(p,1),prove_by_contra(-a,use(yes,hyp(-a)),hyp(-b)))))


class Bits(Trace):
    def bit(self,c,i,d,l,x,e):
        z=V(672)
        return Bex(z,self.n,AND(self.path(c,i,d,e,z),pulse(self.n,l,add(x,z))))

    def pred(self,c,i,d,l,x,t):
        e=V(673)
        return let(e,t,self.bit(c,i,d,l,x,e))

    def widths(self):
        self.dy=hyp(dy(self.n))
        self.shape,self.only,self.doubled,self.fixed,self.joined,self.inside,self.unit,self.constant,self.rotated,self.digits=split(reuse.copy('narrow/widths'),10)
        n=self.n
        j,p,t,y,z=vs(675,5)
        l,a=vs(770,2)
        ll,la,pa0=given([LT(l,n),LT(a,suc(n)),LT(W.Z,a)])
        def forward(h):
            u,v=vs(767,2)
            def got(lu,lv,eq,pv,hit):
                el,ea=parts_equal(suc(n),at(D.zgt,n),l,a,u,v,la,lv,eq)
                return rw(flip(el),lambda k:source(n,k,a,t),rw(flip(ea),lambda k:source(n,u,k,t),hit))
            return peel(h,[u,v],3,got)
        loc=label(n,l,a)
        raw=pulse(n,loc,t)
        self.at_label=close([l,a,t],[ll,la,pa0],equivalence(None,raw,source(n,l,a,t),forward,
            lambda f:put(raw,[(l,ll),(a,la)],pack(refl(loc),pa0,f))))
        rt=hyp(red(n,t,y))
        def direction(k,h):
            def turn(ll,la,eq,p0,f):
                rot=law(self.rotated,n,a,l,z,t,y,column(),self.dy,p0,rt)
                use0=use(proj(rot,k),f)
                return put(pulse(n,j,add(z,y if k==0 else t)),[(l,ll),(a,la)],pack(eq,p0,use0))
            return peel(h,[l,a],3,turn)
        self.shift=close([j,t,y,z],[rt],equivalence(None,pulse(n,j,add(z,t)),pulse(n,j,add(z,y)),
                                lambda h:direction(0,h),lambda h:direction(1,h)))
        return self

    def from_point(self):
        c,i,d,l,x,e,z,w=vs(760,8)
        valid,le,lz,hit=given([self.valid(c,i,d),LT(e,d),LT(z,self.n),self.path(c,i,d,e,z)])
        def require(h):
            def got(lw,g):
                atw,seen=split(g)
                r=V(769)
                def fix(lr,unique):
                    both=proj(unique,1)
                    same=trans(law(both,w,lw,atw),flip(law(both,z,lz,hit)))
                    return rw(same,lambda a:pulse(self.n,l,add(x,a)),seen)
                return get(inst(valid,e,le),r,fix)
            return get(h,w,got)
        raw=self.bit(c,i,d,l,x,e)
        self.point=close([c,i,d,l,x,e,z],[valid,le,lz,hit],equivalence(None,raw,pulse(self.n,l,add(x,z)),require,
                              lambda f:give(raw,z,lz,pair(hit,f))))
        def eliminate(h):
            def got(lw,g):
                eq,t=split(g)
                return rw(eq,lambda s:self.bit(c,i,d,l,x,s),t)
            return get(h,w,got)
        flag=self.pred(c,i,d,l,x,e)
        self.unpack=close([c,i,d,l,x,e],[],equivalence(None,flag,raw,eliminate,
                         lambda h:give(flag,e,at(D.gt,e),pair(refl(e),h))))
        return self


def counter_formula():
    B,U,b,n,m,c,i,d,l,x=pars=vs(600,10)
    T=Tape([V(631),B,U,b])
    S=Bits(T,n,m)
    if settings.slots==11:
        settings.internal=True
        pars=pars+[V(610)]
    body=S.bit(c,i,d,l,x,V(673))
    settings.internal=False
    @cache
    def template(y):
        f=body
        for p,q in zip(pars,unpack_args(y)):
            if p!=q:f=W.sub(f,p,q)
        return f
    def atom(t,y):return let(V(673),t,template(y))
    return atom


def load_count(depth):
    return specialize.copy('counter'+str(depth),counter_formula(),directory=ROOT)


def build_count(name,depth):
    from leanless.smooth import counter as C
    # Initialise the row formula only after the writer and arithmetic have
    # been set up by tw.init. The retained object is purely syntactic.
    atom=None
    def weight(t,v):
        nonlocal atom
        if atom is None:
            atom=counter_formula()
            C.I.bit=lambda x,k:atom(k,x)
        return C.I.digit(pack_args(vs(600,C.slots)),t,v)
    C.tw.init(path(name+str(depth)),weight)
    result=C.statement(depth)
    P.init()
    return result


def test(depth):
    start('bits'+str(depth))
    raw=load_count(depth)
    stats('expanded predicate')
    T=Tape(vs(650,4))
    n,m=vs(654,2)
    S=Bits(T,n,m).widths().from_point()
    p=close([*T.pars,n,m],[S.dy],pack(S.at_label,S.shift,S.point,S.unpack))
    finish(pair(raw,p))


if __name__=='__main__':test(int(sys.argv[1]))
