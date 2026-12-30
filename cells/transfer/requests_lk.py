"""Store the requests of a path as one universally tested set.
This generator rewrites both layers of the existing partial-reader proof.
Only primitive rules are written. No completion or new slot predicate is used.
"""
from prefix_edit import dy
from short import *


def either(fs):
    if len(fs)==1:return fs[0]
    return OR(fs[0],either(fs[1:]))


def select(fs,i,proof):
    if len(fs)==1:return check(fs[0],proof)
    if not i:return ors(check(fs[0],proof),either(fs[1:]))
    return ors(select(fs[1:],i-1,proof),fs[0],False)


def handle(p,branches):
    if len(branches)==1:return branches[0](p)
    a,b=D.data(p)
    return cases(p,branches[0](hyp(a)),handle(hyp(b),branches[1:]))


def limit(xs):
    if len(xs)==1:return xs[0]
    return add(xs[0],limit(xs[1:]))


def member(xs,i):
    if len(xs)==1:return pa(15,xs[0])
    x,y=xs[0],limit(xs[1:])
    if not i:return D.in_sum(x,y)
    return le_le(member(xs[1:],i-1),right(pa(3,y,x),D.in_sum(y,x)))


class Request:
    """A raw transcript has two endpoint reads and four possible edge
    reads. Arrange to call the underlying relation once per query.
    """
    def __init__(self,B,slot,upper):
        self.B,self.slot=B,slot
        self.i,self.c,self.t,_,self.u,self.v=vs(1431 if upper else 431,6)
        self.alpha,self.beta,self.gamma=vs(7573 if upper else 7570,3)
        self.two=twice(W.O)

    def test(self,t,x):
        p=self.i
        loc=AND(LE(mul(twice(t),p),x),LT(x,mul(twice(t),suc(p))))
        low=LT(x,add(mul(twice(t),p),t))
        return Bex(p,suc(x),AND(loc,low))

    def edge(self,c,t,x):
        B,u,v=self.B,self.u,self.v
        bit=self.test(t,x)
        jump=AND(IF(bit,self.slot(u,W.O,v)),IF(-bit,self.slot(u,self.two,v)))
        return some([(u,B),(v,B)],conj(self.slot(c,twice(t),u),self.slot(c,t,v),jump))

    def plain(self,k,s,x,w):
        c,t,B=self.c,self.t,self.B
        trace=Ball(t,k,IF(dy(t),self.edge(c,t,x)))
        return Bex(c,B,conj(self.slot(c,k,s),self.slot(c,W.O,w),trace))

    def list(self,c,k,s,x,w,t,u,v):
        gate=AND(LT(t,k),dy(t))
        bit=self.test(t,x)
        return [(c,k,s,[]),(c,W.O,w,[]),(c,twice(t),u,[gate]),(c,t,v,[gate]),
                (u,W.O,v,[gate,bit]),(u,self.two,v,[gate,-bit])]

    def specs(self,c,k,s,x,w,t,u,v):
        reads=self.list(c,k,s,x,w,t,u,v)
        a,b,d=self.alpha,self.beta,self.gamma
        args=[(q,suc(limit([row[i] for row in reads]))) for i,q in enumerate([a,b,d])]
        choices=[conj(EQ(z,a),EQ(r,b),EQ(y,d),*hs) for z,r,y,hs in reads]
        return args,choices

    def queries(self,c,k,s,x,w,t,u,v):
        args,choices=self.specs(c,k,s,x,w,t,u,v)
        return every(args,IF(either(choices),self.slot(self.alpha,self.beta,self.gamma)))

    def row(self,c,k,s,x,w,t):
        u,v=self.u,self.v
        bounds=IF(AND(LT(t,k),dy(t)),AND(LT(u,self.B),LT(v,self.B)))
        queries=self.queries(c,k,s,x,w,t,u,v)
        return some([(u,suc(self.B)),(v,suc(self.B))],AND(bounds,queries))

    def compact(self,k,s,x,w):
        c,t=self.c,self.t
        return Bex(c,self.B,Ball(t,suc(k),self.row(c,k,s,x,w,t)))

    def batch(self,c,k,s,x,w,t,u,v,root,leaf,edge=None,off=None):
        a,b,d=self.alpha,self.beta,self.gamma
        args,choices=self.specs(c,k,s,x,w,t,u,v)
        reads=self.list(c,k,s,x,w,t,u,v)
        def one(i,data):
            z,p,y,hs=reads[i]
            eq0,eq1,eq2,*extra=split(data,3+len(hs))
            if i>=2 and off:
                return absurd(extra[0],off,self.slot(a,b,d))
            if i==0:proof=root
            elif i==1:proof=leaf
            elif i<4:proof=split(edge,3)[i-2]
            else:proof=use(proj(split(edge,3)[2],i-4),extra[1])
            q=rw(eq0,lambda j:self.slot(j,p,y),proof)
            q=rw(eq1,lambda j:self.slot(a,j,y),q)
            return rw(eq2,lambda j:self.slot(a,b,j),q)
        test=either(choices)
        result=handle(hyp(test),[lambda d,i=i:one(i,d) for i in range(6)])
        return intro_all(args,intro(test,result))

    def extract(self,c,k,s,x,w,t,u,v,lookup,i,*extra):
        reads=self.list(c,k,s,x,w,t,u,v)
        _,choices=self.specs(c,k,s,x,w,t,u,v)
        z,p,y,_=reads[i]
        for q,value in zip([self.alpha,self.beta,self.gamma],[z,p,y]):
            choices=[W.sub(f,q,value) for f in choices]
        req=select(choices,i,pack(refl(z),refl(p),refl(y),*extra))
        terms=[(q,D.bounded_succ(member([row[h] for row in reads],i)))
               for h,q in enumerate([z,p,y])]
        return use(many(lookup,*terms),req)

    def forward(self,k,s,x,w):
        B,c,t,u,v=self.B,self.c,self.t,self.u,self.v
        original=self.plain(k,s,x,w)
        dest=self.compact(k,s,x,w)
        def record(lc,data):
            root,leaf,steps=split(data,3)
            gate=AND(LT(t,k),dy(t))
            row=self.row(c,k,s,x,w,t)
            def active(yes):
                lt,dt=split(yes)
                def got(lu,lv,edge):
                    info=self.batch(c,k,s,x,w,t,u,v,root,leaf,edge)
                    chosen=pair(intro(gate,pair(lu,lv)),info)
                    return put(row,[(u,lt_trans(lu,next_gt(B))),(v,lt_trans(lv,next_gt(B)))],chosen)
                return wrap_ex(use(inst(steps,t,lt),dt),[u,v],got)
            def inactive(no):
                z=W.Z
                bound=at(D.zgt,B)
                off=intro(gate,absurd(hyp(gate),no,AND(LT(z,B),LT(z,B))))
                info=self.batch(c,k,s,x,w,t,z,z,root,leaf,off=no)
                return put(row,[(z,bound),(z,bound)],pair(off,info))
            made=decide(gate,active,inactive)
            return give(dest,c,lc,intro_all([(t,suc(k))],made))
        return intro(original,get(hyp(original),c,record))

    def backward(self,k,s,x,w):
        B,c,t,u,v=self.B,self.c,self.t,self.u,self.v
        original=self.plain(k,s,x,w)
        dest=self.compact(k,s,x,w)
        def record(lc,data):
            z=W.Z
            def start(_,__,info):
                args=(c,k,s,x,w,z,u,v,proj(info,1))
                return pair(self.extract(*args,0),self.extract(*args,1))
            endpoints=wrap_ex(inst(data,z,at(D.zgt,k)),[u,v],start)
            lt,dt=given([LT(t,k),dy(t)])
            def step(_,__,info):
                upper,answers=split(info)
                gate=pair(lt,dt)
                lu,lv=split(use(upper,gate))
                args=(c,k,s,x,w,t,u,v,answers)
                bit=self.test(t,x)
                left=intro(bit,self.extract(*args,4,gate,hyp(bit)))
                right0=intro(-bit,self.extract(*args,5,gate,hyp(-bit)))
                edge=pack(self.extract(*args,2,gate),self.extract(*args,3,gate),pair(left,right0))
                return put(self.edge(c,t,x),[(u,lu),(v,lv)],edge)
            edge=wrap_ex(inst(data,t,lt_trans(lt,next_gt(k))),[u,v],step)
            trace=intro_all([(t,k)],intro(dt.f,edge))
            return give(original,c,lc,pack(*split(endpoints),trace))
        return intro(dest,get(hyp(dest),c,record))

    def lemma(self):
        args=vs(7580,4)
        return gens(args,pair(self.forward(*args),self.backward(*args)))


def both_parts(f):
    tag,x,y=W.expr[-f]
    assert f<0 and tag=='|'
    return -x,-y


def inside(f):
    op,_,body=W.expr[f]
    assert f>0 and op=='E'
    lt,matrix=both_parts(body)
    return W.expr[lt][2],matrix


class Transform:
    def __init__(self,layers):
        self.layers=layers
        self.nodes=[0]
        self.ids=[0]
        self.changed={}
        self.proved={}
        B=V(400)
        self.lower=Request(B,lambda c,k,a:R(add(mul(k,B),c),a),False)
        self.upper=None

    def initialize_upper(self,pattern):
        # The first full upper slot is coded(c,k,w). Replace its three
        # arguments simultaneously, preserving the original log predicate.
        variables=vs(1402,3)
        fresh=vs(7590,3)
        for q,p in zip(variables,fresh):pattern=W.sub(pattern,q,p)
        @cache
        def slot(c,k,w):
            body=pattern
            for q,v in zip(fresh,(c,k,w)):body=W.sub(body,q,v)
            return body
        self.upper=Request(V(1400),slot,True)

    def decode(self,f):
        tag,binder,body=W.expr[f]
        if binder==V(432):
            if self.layers<1:return
            row=self.lower
        elif binder==V(1432):
            if self.layers<2:return
            row=self.upper
        else:return
        # Some unrelated arithmetic witnesses use this variable too.
        if body>0 or W.expr[-body][0]!='|':return
        B,record=inside(f)
        if B!=row.B:return
        if record>0 or W.expr[-record][0]!='|':return
        head,tail=both_parts(record)
        end,trace=both_parts(tail)
        k,implication=inside(-trace)
        _,_,edge=W.expr[-implication]
        _,inner=inside(edge)
        _,more=inside(inner)
        _,rest=both_parts(more)
        _,branch=both_parts(rest)
        conditional,_=both_parts(branch)
        limit,_=inside(-W.expr[conditional][1])
        x=W.expr[limit][1]
        if row is self.lower:s,w=W.expr[head][2],W.expr[end][2]
        else:
            def output(claim):
                _,data=inside(claim)
                _,chosen=both_parts(data)
                _,single=both_parts(chosen)
                _,rule=inside(-single)
                return W.expr[W.expr[-rule][2]][2]
            s,w=output(head),output(end)
        args=k,s,x,w
        # Match the entire old formula, including every variable name.
        if f!=row.plain(*args):
            raise ValueError('record shape',len(self.nodes),show(f,8),show(row.plain(*args),8))
        return row,args

    def replace(self,f):
        if f in self.changed:return self.changed[f][0]
        parts=self.decode(f)
        if parts is None:return f
        row,args=parts
        new=row.compact(*args)
        self.changed[f]=(new,row,args)
        return new

    @cache
    def bridge(self,f,reverse):
        new,row,args=self.changed[f]
        if row not in self.proved:self.proved[row]=row.lemma()
        statement=proj(at(self.proved[row],*args),int(reverse))
        p=use(statement,hyp(new if reverse else f))
        return check(f if reverse else new,p).n

    def name(self,i):return self.nodes[i] if i>0 else -self.nodes[-i]

    def read(self,folder):
        arity={op:i for i,group in enumerate(('id refl eq pa ind','w c or ex all','and cut'))
               for op in group.split()}
        for row in open(folder/'reader.lk'):
            op,*fields=row.split()
            args=list(map(int,fields))
            if op in ('0','1','v','+','*','=','<','R','|','E'):
                f=W.syntax(op,*(args if op=='v' else map(self.name,args)))
                if op=='E':
                    if len(self.nodes)==30318:
                        assert W.expr[f][1]==V(570)
                        self.initialize_upper(f)
                    f=self.replace(f)
                self.nodes.append(f)
            elif op=='end':
                last=self.ids[args[0]]
                break
            elif op=='pa':self.ids.append(W.line('pa',args[0],*map(self.name,args[1:])))
            else:
                k=arity[op]
                arguments=list(map(self.name,args[k:]))
                n=W.line(op,*(self.ids[i] for i in args[:k]),*arguments)
                if op in ('ex','all'):
                    t,g,_=arguments
                    neg=op=='all'
                    e=E(t,-g if neg else g)
                    if self.replace(e)!=e:
                        n=W.line('cut',n,self.bridge(e,neg),-e if neg else e)
                self.ids.append(n)
        assert len(self.changed)>0
        print('Path expressions replaced',len(self.changed))
        mapping=[0]
        def name(i):return mapping[i] if i>0 else -mapping[-i]
        for row in open(folder/'reader.goal'):
            op,*fields=row.split()
            args=list(map(int,fields))
            if op=='goal':return fact(name(args[0]),last)
            mapping.append(W.syntax(op,*(args if op=='v' else map(name,args))))
        raise ValueError('no target')


def prove(folder,path,layers='2'):
    setup(path)
    W.subst_lemma=cache(W.subst_lemma)
    P.init()
    finish(Transform(int(layers)).read(Path(folder)))


if __name__=='__main__':prove(*sys.argv[1:])
