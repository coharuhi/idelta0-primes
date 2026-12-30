"""Specialize the primitive missed-prefix proof at each of the two readers.
Addresses are N*t + c for dyadic t <= L and a state c < N.
"""
from recover import *


def dy(t):
    x,y,a=vs(240,3)
    even=Bex(a,suc(x),EQ(twice(a),x))
    return AND(LT(W.Z,t),every([(x,suc(t)),(y,suc(t))],chain(EQ(mul(x,y),t),LT(W.O,x),even)))


class Decoder:
    def __init__(self,owner,level=None):
        self.t=owner
        self.i=level
        self.is_long=level is None
        self.N,self.L,self.b,self.out=vs(6550 if self.is_long else 6554,4)
        self.U=owner.C.codes
        self.bound=self.U if self.is_long else twice(self.U)
        self.unit=owner.tape.size if self.is_long else owner.P
        self.top=suc(self.L)

    def args(self):return [self.N,self.L,self.b,self.out]

    def project(self,h,j,a,x):
        if self.is_long:h=add(mul(h,self.t.cols),j)
        return R(add(add(self.out,mul(h,self.U)),a),x)

    def position(self,h,c):return add(mul(self.N,h),c)
    def code(self,k,c):return add(mul(self.unit,k),c)

    def side(self,q):
        t=self.t
        offset=add(twice(mul(self.i,self.U)),q)
        return add(t.start0,mul(t.stride,offset))

    def test(self,h,k,c,x):
        t=self.t
        j,a=vs(6560,2)
        if self.is_long:
            hit=AND(t.answer(k,c,j,a),self.project(h,j,a,x))
            return Ball(j,t.cols,Bex(a,self.U,hit))
        hit=AND(t.single(self.side(k),c,a),self.project(h,None,a,x))
        return Bex(a,self.U,hit)

    def parse(self,z,x):
        h,k,c=vs(6562,3)
        code=self.code(k,c)
        body=conj(EQ(z,self.position(h,code)),LT(code,self.N),self.test(h,k,c,x))
        return some([(h,self.top),(k,self.bound),(c,self.unit)],body)

    def raw(self,z,x):
        a,b=vs(6565,2)
        return some([(a,suc(z)),(b,suc(x))],conj(EQ(a,z),EQ(b,x),self.parse(a,b)))

    def graph(self,z,x):
        w=V(6567)
        return AND(self.raw(z,x),Ball(w,self.N,IF(self.raw(z,w),EQ(x,w))))

    def slot(self,c,h,x):return self.graph(add(mul(h,self.N),c),x)

    def missing(self,c,h,x):
        z,j,w=vs(406,3)
        keep=Ball(j,h,IF(dy(j),Ball(w,self.N,IF(self.slot(c,j,w),self.slot(z,j,w)))))
        return -Bex(z,self.N,AND(self.slot(z,h,x),keep))

    def edits(self):
        c,h,x=vs(402,3)
        request=Bex(x,self.N,self.missing(c,h,x))
        return some([(c,self.N),(h,self.top)],AND(dy(h),request))

    def missed(self):
        source=getattr(self.t,'reader_proof','reader')
        raw=specialize.copy(source,self.graph,directory=self.t.C.kit)
        stats('substitute '+('long' if self.is_long else 'short')+' reader')
        self.numeric,th=open_n(at(raw,self.N,self.L,self.b),6)
        c,h,x,y=vs(402,4)
        f,g=self.slot(c,h,x),self.slot(c,h,y)
        unique=use(inst(proj(hyp(f),1),y,hyp(LT(y,self.N))),proj(hyp(g),0))
        pair0=intro_all([(x,self.N),(y,self.N)],intros([f,g],unique))
        single=intro_all([(c,self.N),(h,self.top)],intro(dy(h),pair0))
        return check(self.edits(),use(th,single))


class Public(Columns):
    def readers(self):
        self.level=V(6558)
        self.big=Decoder(self)
        self.little=Decoder(self,self.level)
        self.for_long=self.big.missed()
        self.for_short=gen(self.level,self.little.missed())
        self.numbers=[*self.big.numeric,*self.little.numeric]

    def params(self):
        return [*self.parameters(),*self.geometry(),*self.big.args(),*self.little.args()]


def prove(C):
    t=Public(C)
    t.readers()
    return close(t.params(),[t.two,t.space,*t.numbers],pack(t.raw_family,t.for_long,t.for_short))


if __name__=='__main__':export(prove,*sys.argv[1:])
