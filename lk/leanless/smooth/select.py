"""Choose the least size parameter and then the least successful sample.
Both searches use bounded formulas. The resulting relation is a single
fixed graph with no free auxiliaries, suitable for predicate substitution.
"""
from leanless.smooth.rates import *
from leanless.fastsum import change


def select_graph(tree,positions,q,limit,lq,choice,alternate):
    table={}
    dest={}
    newpoints=[]
    for old in positions:
        new=Bex(q,limit,AND(choice.f,old))
        def recover(lr,data):
            other,pos=split(data)
            eq=least_same(lr,lq,other,choice)
            return rw(eq,lambda s:W.sub(old,q,s),pos)
        table[new,old]=get(hyp(new),alternate,recover)
        table[old,new]=give(new,q,lq,pair(choice,hyp(old)))
        dest[old],dest[-old]=new,-new
        newpoints.append(new)
    @cache
    def replace(f):
        if f in dest:return dest[f]
        if not W.masks[abs(f)]&W.masks[q]:return f
        if f<0:return -replace(-f)
        op,x,y=W.expr[f]
        assert op in ('E','|')
        return W.syntax(op,replace(x),replace(y))
    return change(tree,replace(tree.f),table),newpoints


def minimize(found,q,limit):
    _,p,body=W.expr[found.f]
    valid=-W.expr[-body][2]
    def test(t):return W.sub(valid,p,t)
    goal=Bex(q,limit,minimum(test,limit,q))
    return get(found,q,lambda lq,g:least(test,limit,q,lq,g,goal))


class Select(Rates):
    def witness(self,c,w):
        return Bex(w,suc(self.M),conj(self.valid(c,self.K,self.M),self.span(c,self.K,self.M,w),
                                       LT(mul(self.C,w),self.M)))

    def required(self,c,w):
        return AND(self.limit.f,Bex(c,self.size,self.witness(c,w)))

    def reorganize(self):
        c,w=self.code,self.w
        def got(lw,h):
            good,price=split(h)
            def found(lc,state):
                chosen=give(self.witness(c,w),w,lw,pack(*split(state),price))
                return pair(self.limit,give(-W.expr[-self.required(c,w)][2],c,lc,chosen))
            return get(proj(good,1),c,found)
        return get(self.final,w,got)

    def canonical(self,u):
        c,w,n,C=self.code,self.w,self.n,self.C
        h=self.T.h
        m=sample_size(u)
        M=squares(m,16)
        def enact(f):return W.sub(f,self.M,M)
        search=hyp(Bex(u,h,enact(self.required(c,w))))
        self.search=search
        raw=close([self.M,c,w],[self.limit,*self.main],self.tree)
        l,a,e,v,p=vs(1930,5)
        points=[(l,a,e),(l,a,v),(l,W.O,C),(l,W.O,W.Z),(add(l,a),a,v),(l,twice(a),p),(W.Z,n,v)]
        pos=[enact(self.position(*args)) for args in points]
        def minimum_size(lu,chosen):
            lim,exists=split(proj(chosen,0))
            def minimum_code(lc,code0):
                def proof(lw,conditions):
                    return law(raw,M,c,w,lim,*split(conditions,3))
                tree0=get(proj(code0,0),w,proof)
                tree1,ps=select_graph(tree0,pos,c,self.size,lc,code0,V(961))
                tree2,_=select_graph(tree1,ps,u,h,lu,chosen,V(962))
                return tree2
            return get(minimize(exists,c,self.size),c,minimum_code)
        self.canon=get(minimize(search,u,h),u,minimum_size)
        self.universal=close([*self.T.pars,n,C],[*self.T.assumptions,self.pn,self.high,self.wide,self.dy,search],self.canon)
        stats('canonical')
        return self


def test(depth):
    S=simple(depth,'select',Select)
    S.canonical(V(655))
    finish(S.universal)


if __name__=='__main__':test(int(sys.argv[1]))
