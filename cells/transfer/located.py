"""One parent and q children work simultaneously for the entire merge."""
from window_blocks import *


class Locations:
    def __init__(self,w,v,bits,J,Q,top,last,power,headroom):
        self.w,self.v,self.J,self.Q=w,v,J,Q
        self.r,self.q,self.top=last.r,last.q,top
        self.s,self.C=w.s,w.s.b
        self.product=PlaceProducts(self.C)
        self.levels=self.product.levels(J,Q,self.r,self.q,top,last.top)
        self.words=WindowBlocks(w,v,bits,J,Q,top,last,power,headroom,self.product)
        self.blocks=self.words.lemma()
        self.children,self.parent=self.words.rules()
        self.positive=parts(last.top,[0,0])

    def scale(self,j,t):return self.C.place(mul(j,self.r),t)

    def coordinates(self,j,x,t,T,b):
        q,Q=self.q,self.Q
        c,u,d,y,z,r,h=vs(8004,7)
        child=add(mul(b,q),c)
        pre=self.w.ordered(j,add(mul(add(mul(u,q),c),q),d),x,y)
        assigned=chain(LT(d,q),pre,self.words.block(j,y,child))
        low=Ball(c,q,conj(LT(child,Q),LT(mul(child,t),Q),A(u,A(d,A(y,assigned)))))
        post=self.v.ordered(j,z,x,y)
        known=chain(post,self.scale(suc(j),r),LT(mul(h,r),Q),self.words.block(suc(j),y,h),
                    AND(EQ(r,T),EQ(h,b)))
        high=A(z,A(y,Ball(h,Q,A(r,known))))
        return conj(self.scale(j,t),self.scale(suc(j),T),EQ(T,mul(q,t)),
                    LT(mul(b,T),Q),self.words.block(suc(j),x,b),low,high)

    def target(self,j,x):
        t,T,b=vs(8011,3)
        return some([(t,suc(self.Q)),(T,suc(self.Q)),(b,self.Q)],self.coordinates(j,x,t,T,b))

    def pre(self,j,x,t,T,b,scale,grow,U,full,below,block):
        c,u,d,y=vs(8004,4)
        q,Q=self.q,self.Q
        child=add(mul(b,q),c)
        lc,ld,word=given([LT(c,q),LT(d,q),self.w.ordered(j,add(mul(add(mul(u,q),c),q),d),x,y)])
        pt=parts(scale,[0,0])
        lt=le_le(right(pa(12,t,q),D.factor(pt,q)),same_le(flip(grow)))
        # Every child starts before the end of the parent. Since Q is a
        # multiple of T, the end of this parent is at most Q.
        pT=H(flip(grow),product(self.positive,pt))
        inside=right(flip(full),D.times_l(pT,D.discard(b,U,below)))
        trial=D.add_l(mul(b,q),lc)
        position=D.mul_lt(trial,pt)
        eq=trans(self.C.norm(mul(add(mul(b,q),q),t),mul(mul(q,t),suc(b))),
                 lift(flip(grow),lambda z:mul(z,suc(b))))
        fit=lt_le(H(eq,position),inside)
        less=le_lt(right(pa(12,t,child),D.factor(pt,child)),fit)
        step=le_le(lt,le_le(D.factor(at(D.zgt,b),T),
                            left(pa(12,T,suc(b)),inside)))
        data=law(self.children,j,x,y,b,u,c,d,step,lc,ld,word,block)
        return intro_all([(c,q)],pack(less,fit,close([u,d,y],[ld,word],data)))

    def post(self,j,x,T,b,power,block,only):
        y,z,r,h=vs(8007,4)
        post=hyp(self.v.ordered(j,z,x,y))
        same,room,rule=given([self.scale(suc(j),r),LT(mul(h,r),self.Q),self.words.block(suc(j),y,h)])
        eq=first_unique(r,T,same,power)
        limit=rw(eq,lambda v:LT(mul(h,v),self.Q),room)
        # The parent block agrees for y and x. Apply uniqueness at y.
        copied=law(self.parent,j,x,y,b,z,post,block)
        result=only(y,h,copied,limit,rule)
        proof=close([r],[post,same,room,rule],pair(eq,result))
        return gens([z,y],intro_all([(h,self.Q)],proof))

    def lemma(self):
        j,x,m,t,T,U,b=vs(8014,7)
        lj=hyp(LT(j,self.J))
        Q=self.Q
        def at_stage(lm,lt,lT,lU,data):
            tail,scale,power,rest,grow,full=split(data,6)
            def cell_at(y):return law(self.blocks,suc(j),y,m,T,U,tail,power,rest,full)
            def initial(lb,body):
                width,block,_=split(body,3)
                pt=parts(power,[0,0])
                opposite=hyp(LE(U,b))
                before=H(full,L(pa(12,b,T),width))
                less=prove_by_contra(opposite.f,before,D.times_l(pt,opposite))
                low=self.pre(j,x,t,T,b,scale,grow,U,full,less,block)
                def only(y,h,copied,limit,rule):
                    k=V(8021)
                    def common(_,info):
                        _,_,unique=split(info,3)
                        left0=apply(inst(unique,h,hyp(LT(h,Q))),limit,rule)
                        right0=apply(inst(unique,b,lb),width,copied)
                        return trans(flip(left0),right0)
                    return get(cell_at(y),k,common)
                high=self.post(j,x,T,b,power,block,only)
                result=pack(scale,power,grow,width,block,low,high)
                return put(self.target(j,x),[(t,lt),(T,lT),(b,lb)],result)
            return get(cell_at(x),b,initial)
        result=wrap_ex(inst(self.levels,j,lj),[m,t,T,U],at_stage)
        return intro_all([(j,self.J)],gen(x,result))


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    n,q=V(7449),V(7525)
    w,v=[Ordered(s,n,b) for b in (False,True)]
    w.unique=w.layout.unique(False)
    bits=Bits(s.b)
    last=LastDigit(w,q,bits,hyp(LE(q,n)))
    power=law(Powers(s.b).least(),last.r,q,last.top)
    J,Q=V(4902),V(7664)
    top=hyp(s.b.place(mul(J,w.layout.r),Q))
    room=hyp(LE(w.at(J,w.w),s.h))
    block=Locations(w,v,bits,J,Q,top,last,power,room)
    args=[s.h,s.X,n,q,J,Q,w.layout.r,w.pitch,w.w]
    guards=[last.top,last.fits,w.top,w.layout.shape,w.layout.small,top,room]
    finish(close(args,guards,block.lemma()))


if __name__=='__main__':prove(*sys.argv[1:])
