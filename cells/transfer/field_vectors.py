"""Digits of a bounded field vector. Outside its length the vector is zero."""
from field_laws import *
from field_blocks import Blocks,EditCode,Neighbours


class Vectors:
    def __init__(self,b,bits,c,v,d,U,p):
        self.b,self.bits=b,bits
        self.c,self.v,self.d,self.U,self.p=c,v,d,U,p
        self.pv,self.top,self.space,self.field_place=self.inputs()
        self.pp=parts(self.field_place,[0,0])
        self.pu=parts(self.top,[0,0])
        self.sep=self.bits.separate(p,v,self.field_place)

    def inputs(self):
        return given([LT(W.Z,self.v),self.b.place(self.d,self.U),
                      LT(mul(self.v,self.c),self.d),self.b.place(self.v,self.p)])

    def field(self,x,i):return self.bits.bit(self.p,x,i)

    def digit(self,w,j,i):
        return self.bits.bit(self.U,w,add(mul(self.v,j),i))

    def entry(self,w):
        return lambda j,i:AND(LT(j,self.c),self.digit(w,j,i))

    def read(self,source,j,x):
        i=V(1915)
        return Ball(i,self.v,iff(self.field(x,i),source(j,i)))

    def row(self,w,j,x):return self.read(self.entry(w),j,x)

    def encode(self,source):
        return Blocks(self.b,self.bits,self.c,self.v,self.d,self.U,source).build()

    def obtain(self,source,j,x,fn):
        ex=Neighbours.encode(self,self.p,self.v,self.field_place,self.sep,
                             lambda i:source(j,i),*vs(3040,4))
        return get(ex,x,lambda lx,data:fn(lx,proj(data,0)))

    def same(self,x,lx,y,ly,left0,right0):
        i=V(7088)
        li=hyp(LT(i,self.v))
        both=together(inst(left0,i,li),reverse(inst(right0,i,li)))
        return use(many(self.sep,(x,lx),(y,ly)),intro_all([(i,self.v)],both))

    def zero_bit(self,i):
        bit=self.field(W.Z,i)
        return prove_by_contra(bit,EditCode.positive(self,W.Z,hyp(bit)),pa(15,W.Z))

    def zero(self,source,j,absent):
        i=V(1915)
        li=hyp(LT(i,self.v))
        bit=self.field(W.Z,i)
        goal=source(j,i)
        first=absurd(hyp(bit),self.zero_bit(i),goal)
        last=absurd(hyp(goal),absent(i,li),bit)
        return intro_all([(i,self.v)],pair(intro(bit,first),intro(goal,last)))

    def outside(self,w,j,high):
        def absent(i,li):
            cell=self.entry(w)(j,i)
            return prove_by_contra(cell,proj(hyp(cell),0),high)
        return self.zero(self.entry(w),j,absent)

    def stored(self,w,source,table,j,lj,i,li):
        bit=self.entry(w)(j,i)
        hit=many(table,(j,lj),(i,li))
        out=use(proj(hit,0),proj(hyp(bit),1))
        val=source(j,i)
        back=pair(lj,use(proj(hit,1),hyp(val)))
        return pair(intro(bit,out),intro(val,back))

    def read_back(self,w,source,table,j,lj,read):
        i=V(1915)
        li=hyp(LT(i,self.v))
        both=together(inst(read,i,li),reverse(self.stored(w,source,table,j,lj,i,li)))
        return intro_all([(i,self.v)],both)

    def replace(self,w,t,x,lt):
        old=self.entry(w)
        def new(j,i):return OR(AND(EQ(j,t),self.field(x,i)),AND(-EQ(j,t),old(j,i)))
        z,j,i=vs(3044,3)
        def at(z):
            keep=Ball(i,self.v,iff(self.entry(z)(j,i),old(j,i)))
            return AND(self.row(z,t,x),Ball(j,self.c,IF(-EQ(j,t),keep)))
        goal=Bex(z,self.U,at(z))
        def built(lz,data):
            table=proj(data,1)
            def value(j,lj,i,guard,term,post):
                li=hyp(LT(i,self.v))
                bit=self.stored(z,new,table,j,lj,i,li)
                case=new(j,i)
                _,a,b=W.expr[case]
                good,bad=(b,a) if post else (a,b)
                out=proj(hyp(good),1)
                no=absurd(proj(hyp(bad),0),guard,term)
                yes=ors(pair(guard,hyp(term)),bad,not post)
                result=cases(hyp(case),no,out) if post else cases(hyp(case),out,no)
                return together(bit,pair(intro(case,result),intro(term,yes)))
            q=V(1915)
            row=reverse(value(t,lt,q,refl(t),self.field(x,q),False))
            here=intro_all([(q,self.v)],row)
            diff=hyp(-EQ(j,t))
            lj=hyp(LT(j,self.c))
            kept=value(j,lj,i,diff,old(j,i),True)
            rest=intro_all([(j,self.c)],intro(diff.f,intro_all([(i,self.v)],kept)))
            return give(goal,z,lz,pair(here,rest))
        return get(self.encode(new),z,built)

    def down(self,claim,base,step):
        """Prove claim(t) for all t <= c by bounded induction on the distance."""
        n,t=vs(3047,2)
        c=self.c
        def inv(k):
            return Ball(t,suc(c),IF(LE(c,add(t,k)),claim(t)))
        lt=hyp(LT(t,suc(c)))
        small=D.from_succ(t,c,lt)
        def end(e):return rw(flip(e),claim,base)
        def line(k,proof):
            return intro_all([(t,suc(c))],intro(LE(c,add(t,k)),proof))
        ge=right(pa(1,t),hyp(LE(c,add(t,W.Z))))
        start=line(W.Z,end(D.anti(small,ge)))
        def move(below):
            limit=right(self.b.norm(add(t,suc(n)),add(suc(t),n)),hyp(LE(c,add(t,suc(n)))))
            before=use(inst(hyp(inv(n)),suc(t),under(D.discard(t,c,below))),limit)
            return step(t,below,before)
        after=line(suc(n),with_le(small,move,end))
        all0=at(induction(n,inv(n),start,after),c)
        bound=right(pa(3,c,t),D.in_sum(c,t))
        return intro_all([(t,suc(c))],use(inst(all0,t,lt),bound))

    def theorem(self):
        w,j,x,y=vs(3049,4)
        src=self.entry(w)
        total=Bex(x,self.p,self.row(w,j,x))
        found=self.obtain(src,j,x,lambda lx,r:give(total,x,lx,r))
        lx,ly,A,B=given([LT(x,self.p),LT(y,self.p),self.row(w,j,x),self.row(w,j,y)])
        single=intro_all([(x,self.p),(y,self.p)],intros([A.f,B.f],self.same(x,lx,y,ly,A,B)))
        outside=intro(LE(self.c,j),self.outside(w,j,hyp(LE(self.c,j))))
        write=self.replace(w,j,x,hyp(LT(j,self.c)))
        updates=intro_all([(j,self.c),(x,self.p)],write)
        return gen(w,pair(gen(j,pack(found,single,outside)),updates))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    args=vs(3053,5)
    vec=Vectors(b,Radix(b,0),*args)
    finish(close(args,vec.inputs(),vec.theorem()))


if __name__=='__main__':prove(*sys.argv[1:])
