"""Choose an available ambient length, with its logarithm divisible by six."""
from place_bounds import *


def num(n):
    if n==0:return W.Z
    if n==1:return W.O
    if n%2:return suc(num(n-1))
    return twice(num(n//2))


def positive_num(n):
    if n==1:return pa(6)
    if n%2:return at(D.zgt,num(n-1))
    return twice_pos(positive_num(n//2))


def capacity_floor():
    n=W.O
    for _ in range(32):n=mul(n,twice(W.O))
    return squares(n,3)


class Heights:
    def __init__(self,g):
        self.g,self.b=g,g.b
        self.high=self.shift()
        self.down=self.lower()
        self.threshold=self.fixed()

    def available(self,i):
        H0,X=vs(2814,2)
        return W.E(H0,W.E(X,AND(self.b.place(i,H0),self.b.place(H0,X))))

    def pack(self,i,u,v,low,high):
        X=V(2815)
        body=W.E(X,AND(self.b.place(i,u),self.b.place(u,X)))
        return W.choose(self.available(i),u,W.choose(body,v,pair(low,high)))

    def take(self,proof,u,v,fn):
        return W.unpack(proof,u,lambda f:W.unpack(f,v,lambda data:fn(*split(data))))

    def shift(self):
        # Composition, with a fixed number of cuts. No induction on the
        # statement that a double exponential exists.
        i,u,v=vs(2816,3)
        now=hyp(self.available(i))
        def grow(low,high):
            large=law(self.g.step,i,u,low)
            twice0=law(self.g.product,u,v,high,u,v,high)
            return self.pack(suc(i),twice(u),sq(v),large,twice0)
        step=close([i],[now],self.take(now,u,v,grow))
        def join(n,m,left0,right0):
            mid=law(left0,i,now)
            more=law(right0,add(i,num(n)),mid)
            eq=self.b.norm(add(add(i,num(n)),num(m)),add(i,num(n+m)))
            return close([i],[now],rw(eq,self.available,more))
        jump=join(1,1,step,step)
        jump=join(2,1,jump,step)
        for k in range(7):
            amount=3*(2**k)
            jump=join(amount,amount,jump,jump)
        return jump

    def lower(self):
        i,j,u,v,w,z=vs(2819,6)
        le,top=given([LE(i,j),self.available(j)])
        def high(low,upper):
            def base(lw,hit):
                bound=D.from_succ(w,u,lw)
                def choose0(_,peak):return self.pack(i,w,z,hit,peak)
                return get(law(self.g.products.locate(u,v,upper),w,bound),z,choose0)
            return get(law(self.g.products.locate(j,u,low),i,le),w,base)
        return close([i,j],[le,top],self.take(top,u,v,high))

    def fixed(self):
        # Match the syntax of the capacity theorem's fixed lower bound.
        b=self.b
        first=law(self.g.step,W.Z,W.O,self.g.unit)
        digit=rw(b.norm(suc(W.Z),W.O),lambda n:b.place(n,num(2)),first)
        pl=self.g.unit
        u=W.O
        for i in range(32):
            pl=law(self.g.product,num(i),u,pl,W.O,num(2),digit)
            u=mul(u,num(2))
            pl=rw(b.norm(suc(num(i)),num(i+1)),lambda n:b.place(n,u),pl)
        for i in (32,64,128):
            pl=law(self.g.product,num(i),u,pl,num(i),u,pl)
            u=sq(u)
        return check(b.place(num(256),capacity_floor()),pl)

    def six(self,e):return mul(num(6),e)

    def room(self,m):return mul(num(64),add(m,num(3)))

    def conditions(self,m,e,H0,X):
        return conj(LE(num(64),e),self.b.place(self.six(e),H0),self.b.place(H0,X),
                    LE(capacity_floor(),H0),LE(self.room(m),H0))

    def target(self,n):
        m,t,e,H0,X=vs(2825,5)
        low=AND(self.b.place(m,t),LT(suc(n),twice(t)))
        choices=W.E(e,W.E(H0,W.E(X,self.conditions(m,e,H0,X))))
        return some([(m,suc(n)),(t,suc(suc(n)))],AND(low,choices))

    def cover(self,n):
        b,g=self.b,self.g
        m,t,e,H0,X,k,u,q,r,z=vs(2825,10)
        out=self.target(n)
        def length(lm,lt,info):
            base,large=split(info)
            height=add(m,num(3))
            pl=base
            index,value=m,t
            for _ in range(3):
                pl=law(g.step,index,value,pl)
                index,value=suc(index),twice(value)
            top=rw(b.norm(index,height),lambda i:b.place(i,value),pl)
            def rounded(lk,lu,data):
                low,upper=split(data)
                def start(_,hit):return self.pack(k,u,z,low,hit)
                limit=g.products.locate(height,value,top)
                old=get(law(limit,u,D.from_succ(u,height,lu)),z,start)
                avail=law(self.high,k,old)
                def divide(_,lr,eq):
                    a=add(q,num(64))
                    h=self.six(a)
                    bound=b.derive(h,add(k,num(384)),same_le(flip(eq)),pa(5,r))
                    step=b.derive(add(k,num(7)),h,same_le(eq),weak_lt(lr),pa(5,num(371)))
                    min0=b.derive(num(256),h,pa(5,num(128)),P.scale(num(6),pa(5,q)))
                    possible=law(self.down,h,add(k,num(384)),bound,avail)
                    def found(formed,peak):
                        lower=g.monotone(num(256),h,capacity_floor(),H0,self.threshold,formed,min0)
                        pl=low
                        j,v=k,u
                        for _ in range(7):
                            pl=law(g.step,j,v,pl)
                            j,v=suc(j),twice(v)
                        small=left(b.norm(add(k,num(7)),j),step)
                        size=g.monotone(j,h,v,H0,pl,formed,small)
                        need=b.adj(P.scale(num(64),weak_lt(upper)),self.room(m),v)
                        enough=le_le(need,size)
                        below=right(pa(3,num(64),q),D.in_sum(num(64),q))
                        facts=pack(below,formed,peak,lower,enough)
                        def at_a(a):return W.E(H0,W.E(X,self.conditions(m,a,H0,X)))
                        end=W.choose(W.E(X,self.conditions(m,a,H0,X)),X,facts)
                        raised=W.choose(at_a(a),H0,end)
                        choices=W.choose(W.E(e,at_a(e)),a,raised)
                        return put(out,[(m,lm),(t,lt)],pair(info,choices))
                    return self.take(possible,H0,X,found)
                return wrap_ex(at(use(at(D.div,num(6)),positive_num(6)),k),[q,r],divide)
            pos=le_lt(pa(5,m),add_pos_left(m,positive_num(3)))
            return wrap_ex(law(g.floor,height,pos),[k,u],rounded)
        return wrap_ex(law(g.floor,suc(n),at(D.zgt,n)),[m,t],length)


def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    b=Book(Path(directory)/'capacity.lk')
    h=Heights(Growth(b))
    n=V(2835)
    finish(gen(n,h.cover(n)))


if __name__=='__main__':prove(*sys.argv[1:])
