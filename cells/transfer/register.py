"""An incidence table defined by the canonical enumeration and hole readings."""
from enumeration import *
from child_row import Child
from parent_row import Parent


class Register:
    def __init__(self,board,M,addr):
        self.board,self.rows,self.M,self.addr=board,board.rows,M,addr
        self.C,self.K,self.q,self.N=board.C,board.K,board.q,board.N
        self.P=sq(sq(sq(self.C.H)))
        self.S=mul(self.P,self.q)

    def bind(self,theorem,final):
        self.small,self.total,self.present,self.unique=split(take(theorem,final),4)

    def label(self,k,c,i,h):return self.board.entry(k,c,i,h)

    def image(self,k,h):
        c,i=vs(8065,2)
        return some([(c,self.q),(i,self.K)],self.label(k,c,i,h))

    def reading(self,h,s):return R(add(self.addr,h),s)

    def edge(self,s,k):
        c,i,h=vs(8067,3)
        kind=OR(EQ(s,add(self.S,c)),AND(LT(s,self.S),self.reading(h,s)))
        return some([(c,self.q),(i,self.K),(h,self.N)],AND(self.label(k,c,i,h),kind))

    def token(self,k,lk,c,lc,i,li,h,lh,entry):
        return (k,lk,c,lc,i,li,h,lh,entry)

    def unpack(self,k,lk,vars0,fn):
        c,i,h=vars0
        def call(lc,li,lh,p):return fn(self.token(k,lk,c,lc,i,li,h,lh,p))
        return wrap_ex(inst(self.total,k,lk),[c,i,h],call)

    def compare(self,X,Y):
        def args(row):return list(zip(row[:8:2],row[1:8:2]))
        return apply(many(self.unique,*args(X),*args(Y)),X[-1],Y[-1])

    def same(self,X,Y):return split(use(proj(self.compare(X,Y),0),refl(X[0])),3)

    def represented(self,X):
        k,lk,c,lc,i,li,h,lh,p=X
        return put(self.image(k,h),[(c,lc),(i,li)],p)

    def view(self,post,y,b,t,s,col):
        cls=Parent if post else Child
        view=cls(self.rows.f,y,b,t,self.M,s,col,None)
        view.image=self.image
        return view

    def functions(self):
        k,h,v=vs(7869,3)
        c,i,d,j=vs(8070,4)
        lk,lh,lv,a,b=given([LT(k,self.M),LT(h,self.N),LT(v,self.N),self.image(k,h),self.image(k,v)])
        def first(lc,li,p):
            X=self.token(k,lk,c,lc,i,li,h,lh,p)
            def second(ld,lj,r):return self.same(X,self.token(k,lk,d,ld,j,lj,v,lv,r))[2]
            return wrap_ex(b,[d,j],second)
        same=wrap_ex(a,[c,i],first)
        fn=intro_all([(k,self.M),(h,self.N),(v,self.N)],intros([a.f,b.f],same))
        k,v,h=vs(7858,3)
        lk,lv,lh,a,b=given([LT(k,self.M),LT(v,self.M),LT(h,self.N),self.image(k,h),self.image(v,h)])
        def before(lc,li,p):
            X=self.token(k,lk,c,lc,i,li,h,lh,p)
            def other(ld,lj,r):
                Y=self.token(v,lv,d,ld,j,lj,h,lh,r)
                return use(proj(self.compare(X,Y),1),refl(h))
            return wrap_ex(b,[d,j],other)
        eq=wrap_ex(a,[c,i],before)
        inj=intro_all([(k,self.M),(v,self.M),(h,self.N)],intros([a.f,b.f],eq))
        return fn,inj

    def assign(self,X):
        k,lk,c,lc,i,li,h,lh,p=X
        s=add(self.S,c)
        tag=ors(refl(s),AND(LT(s,self.S),self.reading(h,s)))
        return put(self.edge(s,k),[(c,lc),(i,li),(h,lh)],pair(p,tag))

    def assigned(self,k,lk,c,lc,hit,fn):
        d,j,h=vs(8074,3)
        s=add(self.S,c)
        def witness(ld,lj,lh,data):
            entry,tag=split(data)
            left0,right0=W.expr[tag.f][1:]
            yes=cancel_left(hyp(left0),c,d)
            no=absurd(proj(hyp(right0),0),D.in_sum(self.S,c),EQ(c,d))
            eq=cases(tag,yes,no)
            proof=rw(flip(eq),lambda z:self.label(k,z,j,h),entry)
            return fn(self.token(k,lk,c,lc,j,lj,h,lh,proof))
        return wrap_ex(hit,[d,j,h],witness)

    def ownership(self):
        k,r,c=vs(4410,3)
        lk,lc,hit=given([LT(k,self.M),LT(c,self.q),self.edge(add(self.S,c),k)])
        def body(v):
            only=Ball(c,self.q,IF(hit.f,EQ(c,v)))
            return AND(self.edge(add(self.S,v),k),only)
        target=Bex(r,self.q,body(r))
        def ready(X):
            same=self.assigned(k,lk,c,lc,hit,lambda Y:self.same(Y,X)[0])
            only=intro_all([(c,self.q)],intro(hit.f,same))
            return give(target,X[2],X[3],pair(self.assign(X),only))
        return intro_all([(k,self.M)],self.unpack(k,lk,vs(8077,3),ready))

    def into_row(self,X,s,ls,reading):
        k,lk,c,lc,i,li,h,lh,p=X
        tag=ors(pair(ls,reading),EQ(s,add(self.S,c)),False)
        return put(self.edge(s,k),[(c,lc),(i,li),(h,lh)],pair(p,tag))

    def from_row(self,k,lk,s,ls,edge,fn):
        c,i,h=vs(8080,3)
        def choice(lc,li,lh,data):
            entry,tag=split(data)
            a,b=W.expr[tag.f][1:]
            err=absurd(L(hyp(a),ls),D.in_sum(self.S,c),self.reading(h,s))
            read0=cases(tag,err,proj(hyp(b),1))
            return fn(self.token(k,lk,c,lc,i,li,h,lh,entry),read0)
        return wrap_ex(edge,[c,i,h],choice)

    def position(self,u,d):return add(mul(u,self.q),d)

    def in_range(self,u,lu,d,ld):
        pos=product(self.rows.f.positive,self.rows.f.positive)
        step=D.times_r(D.discard(u,self.P,lu),pos)
        return lt_le(D.add_l(mul(u,self.q),ld),self.C.adj(step,add(mul(u,self.q),self.q),self.S))

    def readable(self):
        h,u,d,e=vs(8083,4)
        def at0(v):return self.reading(h,self.position(u,v))
        only=Ball(e,self.q,IF(at0(e),EQ(e,d)))
        return every([(h,self.N),(u,self.P)],Bex(d,self.q,AND(at0(d),only)))

    def frequency(self,readable):
        k,u,d,e=vs(4500,4)
        lk,lu,le=given([LT(k,self.M),LT(u,self.P),LT(e,self.q)])
        def at0(v):return self.edge(self.position(u,v),k)
        target=Bex(d,self.q,AND(at0(d),Ball(e,self.q,IF(at0(e),EQ(e,d)))))
        def choice(X):
            h,lh=X[6:8]
            def here(ld,data):
                reading,only=split(data)
                hit=self.into_row(X,self.position(u,d),self.in_range(u,lu,d,ld),reading)
                def compare(Y,marked):
                    eq=self.same(Y,X)[2]
                    raw=rw(eq,lambda z:self.reading(z,self.position(u,e)),marked)
                    return use(inst(only,e,le),raw)
                other=self.from_row(k,lk,self.position(u,e),self.in_range(u,lu,e,le),hyp(at0(e)),compare)
                law0=intro_all([(e,self.q)],intro(at0(e),other))
                return give(target,d,ld,pair(hit,law0))
            return get(many(readable,(h,lh),(u,lu)),d,here)
        result=self.unpack(k,lk,vs(8087,3),choice)
        return intro_all([(k,self.M),(u,self.P)],result)

    def matching(self,c,lc,view):
        a,i,k=vs(7873,3)
        h,v=vs(8090,2)
        cell=self.rows.child(c)
        la,best,li,lk,edge=given([LT(a,cell.limit),cell.best(a),LT(i,a),
                                  LT(k,self.M),self.edge(add(self.S,c),k)])
        small=lt_le(li,D.from_succ(a,self.K,la))
        def tie(X,rep):
            index,h,lh=X[4],X[6],X[7]
            target=view.match(a,index,k)
            member=give(-W.expr[-target][2],h,lh,pair(rep,self.represented(X)))
            return pair(self.assign(X),member)
        def number(lh,rep):
            choice=give(self.rows.picked(c,i,h),a,la,pack(best,li,rep))
            rule=use(many(self.present,(c,lc),(i,small),(h,lh)),choice)
            def got(lk,entry):
                X=self.token(k,lk,c,lc,i,small,h,lh,entry)
                return give(Bex(k,self.M,view.match(a,i,k)),k,lk,tie(X,rep))
            return get(rule,k,got)
        found=get(cell.exists(a,i,li,proj(best,0)),h,number)
        forward=intro_all([(i,a)],found)
        def original(X):
            pick=split(X[-1],3)[2]
            j=X[4]
            def size(lv,record):
                current,lj,rep=split(record,3)
                less=use(inst(proj(best,1),v,lv),proj(current,0))
                more=use(inst(proj(current,1),a,la),proj(best,0))
                eq=D.anti(less,more)
                chosen=rw(eq,lambda z:cell.representative(z,j,X[6]),rep)
                return give(Bex(i,a,view.match(a,i,k)),j,H(eq,lj),tie(X,chosen))
            return get(pick,v,size)
        back=self.assigned(k,lk,c,lc,edge,original)
        backward=intro_all([(k,self.M)],intro(edge.f,back))
        result=intro_all([(a,cell.limit)],intro(best.f,pair(forward,backward)))
        return check(view.correspondence(),result)

    def complete(self):
        c=V(8092)
        r=self.rows
        view=self.view(False,r.x,add(mul(r.b,self.q),c),r.t,add(self.S,c),None)
        fn,inj=self.functions()
        assert fn.f==view.functional() and inj.f==view.injective()
        owns=self.ownership()
        matches=intro_all([(c,self.q)],self.matching(c,hyp(LT(c,self.q)),view))
        freq=intro(self.readable(),self.frequency(hyp(self.readable())))
        return pack(self.small,fn,inj,owns,matches,freq)


def prove(C):
    K,A,base=vs(7698,3)
    x,b,t=vs(7835,3)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    rows=Branches(f,x,b,t)
    kh=hyp(LE(K,C.H))
    cap,laws=build(f,kh)
    board=Enumeration(rows,C.family(laws)(x,b,t))
    M,addr=vs(8093,2)
    data=Register(board,M,addr)
    C.edge=data.edge
    final=board.col.given(board.limit,M)
    data.bind(board.theorem(cap),final)
    body=close([x,b,t,addr],[f.positive,f.pad.pos,f.pad.disjoint,rows.pos],
               claim([final],data.complete()))
    return close([K,A,base,*f.args()],[kh],pack(f.laws,laws,body))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
