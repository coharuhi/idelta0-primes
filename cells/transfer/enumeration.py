"""Number the occupied child positions without a code for a sequence."""
from branches import *
from colour_count import rank_hit


class Enumeration:
    def __init__(self,rows,col=None):
        self.rows=rows
        self.C,self.K,self.q,self.N=rows.C,rows.K,rows.q,rows.N
        self.limit=mul(self.K,self.q)
        self.bit=Indicator(self.C,self.occupied)
        self.col=col

    def index(self,c,i):return add(mul(self.K,c),i)

    def occupied(self,p):
        c,i=vs(8035,2)
        return some([(c,self.q),(i,self.K)],AND(EQ(p,self.index(c,i)),self.rows.active(c,i)))

    def entry(self,k,c,i,h):
        return conj(LT(k,self.C.B),self.col.graph(self.index(c,i),k),self.rows.picked(c,i,h))

    def inside(self,c,i,lc,li):
        p=self.index(c,i)
        _,hi=D.under(self.K,p,self.rows.f.positive,c,i,li,refl(p))
        return lt_le(hi,D.times_l(self.rows.f.positive,D.discard(c,self.q,lc)))

    def strict(self):
        # If prefix p is followed by a hit, any later prefix has larger value.
        p,k,u,v,t=vs(8037,5)
        le=hyp(LE(u,self.limit))
        old=self.col.given(p,k)
        new=self.col.given(u,v)
        hit=hyp(self.occupied(p))
        def inv(z,r):return IF(LT(p,z),LT(k,r))
        def start(xs):
            return intro(LT(p,W.Z),absurd(hyp(LT(p,W.Z)),pa(5,p),LT(k,xs[0][0])))
        def move(lt,prev,before,after):
            X,Y=before[0],after[0]
            little=lt_le(lt,le)
            hyp0=hyp(LT(p,suc(t)))
            def past(earlier):
                less=use(prev,earlier)
                def change(U):
                    eq=self.col.step(t,little,Y,X,U)
                    return H(flip(eq),lt_le(less,D.in_sum(X[0],U[0])))
                return self.bit.pick(t,change)
            def same(e):
                present=rw(e,self.occupied,hit)
                known=rw(e,lambda a:self.col.graph(a,k),old[2])
                unique=self.col.same(t,(k,old[1],known),X)
                eq=self.col.step(t,little,Y,X,self.bit.value(t,present))
                return H(flip(eq),L(flip(unique),next_gt(X[0])))
            result=with_le(D.from_succ(p,t,hyp0),past,same)
            return intro(hyp0.f,result)
        result=induct(u,t,8042,lambda z:[(self.col,z)],inv,start,move)
        return close([p,u],[le,hit],claim([old,new],take(result,new)))

    def total(self,laws,final):
        k,p,c,i,h=vs(8044,5)
        lk=hyp(LT(k,final[0]))
        target=some([(c,self.q),(i,self.K),(h,self.N)],self.entry(k,c,i,h))
        exists=rank_hit(self.C,self.col,self.bit,self.limit,k,final,lk)
        def found(lp,data):
            small,prefix,hit=split(data,3)
            def coords(lc,li,proof):
                eq,active=split(proof)
                table=many(laws,(c,lc),(i,li))
                rank=rw(eq,lambda z:self.col.graph(z,k),prefix)
                def member(lh,pick):
                    return put(target,[(c,lc),(i,li),(h,lh)],pack(small,rank,pick))
                return get(use(proj(table,0),active),h,member)
            return wrap_ex(hit,[c,i],coords)
        return intro_all([(k,final[0])],get(exists,p,found))

    def present(self,laws,strict,final):
        c,i,h,k=vs(8049,4)
        lc,li,pick=given([LT(c,self.q),LT(i,self.K),self.rows.picked(c,i,h)])
        lh=hyp(LT(h,self.N))
        table=many(laws,(c,lc),(i,li))
        active=proj(use(inst(proj(table,1),h,lh),pick),0)
        p=self.index(c,i)
        hit=put(self.occupied(p),[(c,lc),(i,li)],pair(refl(p),active))
        target=Bex(k,final[0],self.entry(k,c,i,h))
        def numbered(A):
            larger=take(law(strict,p,self.limit,pa(15,self.limit),hit),A,final)
            lk=use(larger,self.inside(c,i,lc,li))
            return give(target,k,lk,pack(A[1],A[2],pick))
        result=read([(self.col,p,k)],numbered)
        return intro_all([(c,self.q),(i,self.K),(h,self.N)],intro(pick.f,result))

    def unique(self,laws,strict,final):
        k,c,i,h,v,d,j,g=vs(8053,8)
        args=[(k,final[0]),(c,self.q),(i,self.K),(h,self.N),
              (v,final[0]),(d,self.q),(j,self.K),(g,self.N)]
        _,lc,li,lh,_,ld,lj,lg=given([LT(a,b) for a,b in args])
        first,second=given([self.entry(k,c,i,h),self.entry(v,d,j,g)])
        lk,X,one=split(first,3)
        lv,Y,two=split(second,3)
        p,z=self.index(c,i),self.index(d,j)
        def records(c,i,h,lc,li,lh,proof):
            rules=proj(many(laws,(c,lc),(i,li)),1)
            active,_,_,_,same,disjoint=split(use(inst(rules,h,lh),proof),6)
            a=self.index(c,i)
            hit=put(self.occupied(a),[(c,lc),(i,li)],pair(refl(a),active))
            return hit,same,disjoint
        a,fn,inj=records(c,i,h,lc,li,lh,one)
        b,_,_=records(d,j,g,ld,lj,lg,two)
        A,B=(k,lk,X),(v,lv,Y)
        old=hyp(EQ(k,v))
        def before(lt):
            bound=weak_lt(self.inside(d,j,ld,lj))
            small=use(take(law(strict,p,z,bound,a),A,B),lt)
            return absurd(H(flip(old),small),pa(15,k),EQ(p,z))
        def after(lt):
            bound=weak_lt(self.inside(c,i,lc,li))
            small=use(take(law(strict,z,p,bound,b),B,A),lt)
            return absurd(H(old,small),pa(15,v),EQ(p,z))
        eq=tri(p,z,before,lambda e:e,after)
        s,t=split_digit(self.rows.f.positive,c,d,i,j,li,lj,eq)
        other=rw(flip(s),lambda w:self.rows.picked(w,j,g),two)
        here=rw(flip(t),lambda w:self.rows.picked(c,w,g),other)
        hole=use(inst(fn,g,lg),here)
        yes=intro(old.f,pack(s,t,hole))
        same=hyp(EQ(h,g))
        mark=rw(flip(same),lambda w:self.rows.picked(d,j,w),two)
        e,f=split(use(many(inj,(d,ld),(j,lj)),mark))
        move=trans(lift(e,lambda w:self.index(w,i)),lift(f,lambda w:self.index(d,w)))
        rank=rw(move,lambda w:self.col.graph(w,k),X)
        back=intro(same.f,self.col.same(z,(k,lk,rank),B))
        return intro_all(args,intros([first.f,second.f],pair(yes,back)))

    def theorem(self,cap):
        laws=self.rows.laws()
        strict=self.strict()
        final=self.col.given(self.limit,V(8061))
        bound=right(pa(10,self.limit),self.col.bound_at(self.limit,final))
        total=self.total(laws,final)
        complete=self.present(laws,strict,final)
        unique=self.unique(laws,strict,final)
        return claim([final],pack(le_le(bound,cap),total,complete,unique))


def build(f,kh,level=1):
    C=f.C
    x,b,t=vs(8062,3)
    le=le_le(kh,le_le(D.factor(C.hp,C.H),D.factor(C.high[1],sq(C.H))))
    cap=mul_le(le,mul_le(le,le))
    board=Enumeration(Branches(f,x,b,t))
    assert cap.f==LE(board.limit,C.below())
    laws=C.sum('number the canonical child representatives',[x,b,t],cap,board.bit,level)
    return cap,laws


def prove(C):
    K,A,base=vs(7698,3)
    x,b,t=vs(7835,3)
    f=OccupiedCells(C,K,A,base)
    f.prepare()
    rows=Branches(f,x,b,t)
    kh=hyp(LE(K,C.H))
    cap,laws=build(f,kh)
    board=Enumeration(rows,C.family(laws)(x,b,t))
    body=close([x,b,t],[f.positive,f.pad.pos,f.pad.disjoint,rows.pos],board.theorem(cap))
    return close([K,A,base,*f.args()],[kh],pack(f.laws,laws,body))


if __name__=='__main__':export(prove,*sys.argv[1:],sums=Applied)
