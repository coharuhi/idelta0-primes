"""Join the short list and the long grid by one embedded row shift."""
from sample_steps import *


class Stored(SliceTests):
    def background(self,t,v):
        # The parameter named seed is now the sample index.
        pos=add(mul(mul(self.d,sq(self.w)),t),v)
        return R(add(V(7351),pos),self.seed)


class Embedding(Samples):
    def slot_mask(self,x,a):
        s=self.s
        t=V(7400)
        return Bex(t,s.w,AND(EQ(self.slot(t,evaluate(s.A,t)),a),s.entry(x,t)))

    def identify(self,x,t,lt,B):
        s=self.s
        v=evaluate(B,t)
        p=self.slot(t,v)
        mask=self.slot_mask(x,p)
        actual=AND(s.meet(B,t),s.entry(x,t))
        r=V(7401)
        def row(lr,data):
            same,yes=split(data)
            bounds=[hyp(LT(b,s.d)) for b in B]
            low=law(s.width,*s.A,r,*s.limits,lr)
            high=law(s.width,*B,t,*bounds,lt)
            positive=product(s.pd,product(s.pw,s.pw))
            at_r=evaluate(s.A,r)
            where,eq=split_digit(positive,r,t,at_r,v,low,high,same)
            hit=rw(where,lambda u:s.entry(x,u),yes)
            contact=rw(where,lambda u:EQ(evaluate(s.A,u),v),eq)
            return pair(contact,hit)
        forward=get(hyp(mask),r,row)
        at_t,value=split(hyp(actual))
        place=lift(at_t,lambda u:self.slot(t,u))
        backward=give(mask,t,lt,pair(place,value))
        return pair(intro(mask,forward),intro(actual,backward))

    def embed(self,x):
        target=lambda a:self.slot_mask(x,a)
        return self.s.encode(self.Y,self.T,self.top,self.S,target,*vs(7402,4))

    def linked(self,x,y,encoded,f):
        s=self.s
        u=s.seed
        start=self.grid(self.T,y,'plain')
        finish=masked(s)
        def point(B,t,lt):
            a=self.slot(t,evaluate(B,t))
            la=self.at_slot(B,t,lt)
            entry=together(inst(encoded,a,la),self.identify(x,t,lt,B))
            right=self.beta(a,u)
            chosen=self.chosen(self.T,u,a)
            truth=pair(intro(chosen,proj(hyp(chosen),1)),intro(right,pair(la,hyp(right))))
            return rearrange(entry,negated(truth))
        row=lift_rows(start,u,finish,x,point)
        return lift_test(start,u,finish,x,f,False,row)

    def lemma(self):
        s=self.s
        x,y,f=vs(7406,3)
        u=s.seed
        old=self.test(self.T,f,y,u,'plain')
        new=masked(s).direct_test(f,x,False)
        result=Bex(y,self.Y,every([(u,s.P),(f,s.L)],iff(old,new)))
        def got(ly,info):
            same=self.linked(x,y,proj(info,0),f)
            return give(result,y,ly,intro_all([(u,s.P),(f,s.L)],same))
        return gen(x,get(self.embed(x),y,got))

    def target(self,i,z,j):
        a=self.s.bits.bit(self.s.X,z,j)
        return mux(EQ(i,j),-a,a)

    def toggle_word(self,i,z,y):
        s=self.s
        j=V(1915)
        return Ball(j,s.h,iff(s.bits.bit(s.X,y,j),self.target(i,z,j)))

    def matches(self,i,f,g):
        s=self.s
        z,y=vs(7409,2)
        return every([(z,s.X),(y,s.X)],chain(self.toggle_word(i,z,y),
                     s.accepts(f,z),s.accepts(g,y)))

    def flip_back(self):
        """Switch the tested word, keeping the seed and row shift fixed."""
        s=self.s
        raw=masked(s)
        z,y,f,g,x=vs(7411,5)
        i=s.i
        relation=hyp(self.matches(i,f,g))
        start=raw.direct_test(f,x,True)
        end=raw.direct_test(g,x,False)
        separation=s.bits.separate(s.X,s.h,s.topX)
        pack0=s.encode(s.X,s.h,s.topX,separation,lambda j:self.target(i,z,j),*vs(7416,4))
        def old(lz,proof):
            generated,hit=split(proof)
            def new(ly,information):
                word=proj(information,0)
                accept=apply(many(relation,(z,lz),(y,ly)),word,hit)
                j=V(1915)
                lj=hyp(LT(j,s.h))
                a,b=inst(generated,j,lj),inst(word,j,lj)
                at_i=EQ(i,j)
                data=raw.direct(j,x)
                val=s.bits.bit(s.X,z,j)
                def point(condition):
                    old=together(a,selected(at_i,-data,data,condition))
                    now=together(b,selected(at_i,-val,val,condition))
                    return together(now,negated(old) if condition.f==at_i else old)
                same=decide(at_i,point,point)
                graph=intro_all([(j,s.h)],same)
                return give(end,y,ly,pair(graph,accept))
            return get(pack0,y,new)
        return close([f,g,s.seed,x],[relation,start],get(hyp(start),z,old))

def prove(directory,path):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    s=Stored(Path(directory))
    model=Embedding(s)
    args=[s.h,s.X,s.w,s.d,*s.A,s.rule,s.testbase,model.Y,model.rule,model.T]
    guard=[s.topX,s.pw,s.pd,model.top,model.width,*s.limits]
    finish(close(args,guard,pair(model.lemma(),model.flip_back())))


if __name__=='__main__':prove(*sys.argv[1:])
