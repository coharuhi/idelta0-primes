"""Decode both comparison menus. All three ranges of operational rows
are evaluated by bounded formulas in the mask and challenge counters."""
from sampled_rows import *
from row_shift import masked,index


def either_of(branches):
    if len(branches)==1:return branches[0]
    return OR(branches[0],either_of(branches[1:]))


def introduce(branches,i,proof):
    if len(branches)==1:return proof
    if i==0:return ors(proof,either_of(branches[1:]))
    return ors(introduce(branches[1:],i-1,proof),branches[0],False)


def eliminate(proof,n,fn,i=0):
    if i==n-1:return fn(i,proof)
    _,a,b=W.expr[proof.f]
    return cases(proof,fn(i,hyp(a)),eliminate(hyp(b),n,fn,i+1))


class Comparisons:
    def zones(self):
        top=add(self.list_origin,mul(self.four,self.list_length))
        return given([LE(self.C.below(),self.list_origin),LE(top,self.origin)])

    def guards(self):return [*super().guards(),*self.zones()]

    def short_loc(self,i,y,z,f,lane):
        base=self.pair_base(i,y,z,f)
        if lane%2:base=suc(base)
        return add(base,twice(W.O)) if lane>=2 else base

    def short_hit(self,i,y,z,f,lane,u):
        return self.stages.test(i,f,z if lane%2 else y,u,'last' if lane>=2 else 'plain')

    def short_fields(self,k,u,i,y,z,f):
        return [AND(EQ(k,self.short_loc(i,y,z,f,b)),self.short_hit(i,y,z,f,b,u)) for b in range(4)]

    def short_rows(self,k,u):
        t=self.stages
        i,y,z,f=vs(2921,4)
        args=[(i,suc(t.T)),(y,t.Y),(z,t.Y),(f,t.L)]
        return some(args,either_of(self.short_fields(k,u,i,y,z,f)))

    def long_loc(self,A,f,u,lane):
        c=self.column_pair(index(A,self.sample.d),f)
        loc=self.address(c,u)
        return add(loc,self.P) if lane else loc

    def long_hit(self,A,f,u,lane,x):
        view=self.sample.choose_row(A)
        view.seed=u
        return masked(view).direct_test(f,x,bool(lane))

    def long_fields(self,k,x,A,f,u):
        return [AND(EQ(k,self.long_loc(A,f,u,b)),self.long_hit(A,f,u,b,x)) for b in range(2)]

    def long_rows(self,k,x):
        s=self.sample
        A=vs(2925,3)
        f,u=vs(2928,2)
        args=[*[(q,s.d) for q in A],(f,s.L),(u,s.P)]
        return some(args,either_of(self.long_fields(k,x,A,f,u)))

    def alternatives(self,k,x):
        return (AND(LT(k,self.origin),self.short_rows(k,x)),
                AND(LE(self.origin,k),self.long_rows(k,x)))

    def upper(self,k,x):
        return AND(LE(self.C.below(),k),OR(*self.alternatives(k,x)))

    def exclude_lower(self,k,x,large,goal):
        l,u=vs(2930,2)
        def impossible(ll,lu,entry):
            same=proj(entry,0)
            eq=lift(pa(12,self.P,l),lambda z:add(z,u))
            small=L(eq,within(self.C.high[3],ll,lu))
            inside=L(flip(same),H(pa(12,self.P,self.p),small))
            return absurd(inside,large,goal)
        return wrap_ex(hyp(self.lower(k,x)),[l,u],impossible)

    def verify(self,k,x,high,position,goal,after,entry,check_row):
        before,later=self.alternatives(k,x)
        fields=[before,later]
        wrong=hyp(fields[not after])
        bad=absurd(proj(wrong,0),position,goal)
        right0=check_row(proj(hyp(fields[after]),1))
        arms=[bad,right0] if after else [right0,bad]
        good=cases(proj(hyp(self.upper(k,x)),1),*arms)
        forward=cases(hyp(self.probe(k,x)),self.exclude_lower(k,x,high,goal),good)
        actual=ors(pair(position,entry),wrong.f,not after)
        yes=ors(pair(high,actual),self.lower(k,x),False)
        return pair(intro(self.probe(k,x),forward),intro(goal,yes))

    def short_id(self,i,y,z,f,lane):
        t=self.stages
        data=add(mul(t.Y,add(mul(t.Y,i),y)),z)
        key=t.key(data,f)
        two=twice(W.O)
        v=[W.Z,W.O,two,suc(two)][lane]
        return key,v

    def short_proof(self):
        t,C=self.stages,self.C
        i,y,z,f,u=vs(7384,5)
        args=[(i,suc(t.T)),(y,t.Y),(z,t.Y),(f,t.L),(u,self.P)]
        li,ly,lz,lf,lu=bounds=given([LT(a,n) for a,n in args])
        room,ceiling=self.zones()
        width=within(t.pY,within(t.pY,li,ly),lz)
        mask=within(t.posL,width,lf)
        two=twice(W.O)
        values=[W.Z,W.O,two,suc(two)]
        def increase(v):
            tail=C.norm(suc(suc(two)),self.four)
            if v==suc(two):return H(tail,next_gt(v))
            return lt_trans(next_gt(v),increase(suc(v))) if v!=W.Z else self.pos4
        low=[self.pos4,lt_trans(next_gt(W.O),increase(two)),increase(two),increase(suc(two))]
        a,b,c,d=vs(2932,4)
        def row(lane):
            k=self.short_loc(i,y,z,f,lane)
            key,delta=self.short_id(i,y,z,f,lane)
            base=add(mul(self.four,key),delta)
            eq=C.norm(k,add(self.list_origin,base))
            high=le_le(room,right(flip(eq),D.in_sum(self.list_origin,base)))
            fit=within(self.pos4,mask,low[lane])
            bound=lt_le(L(flip(eq),D.add_l(self.list_origin,fit)),ceiling)
            goal=self.short_hit(i,y,z,f,lane,u)
            intro0=introduce(self.short_fields(k,u,i,y,z,f),lane,pair(refl(k),hyp(goal)))
            witness=put(self.short_rows(k,u),list(zip([i,y,z,f],bounds)),intro0)
            def decode(l,lb,lc,ld,fields):
                def piece(other,record):
                    same,hit=split(record)
                    key2,delta2=self.short_id(a,b,c,d,other)
                    rhs=add(self.list_origin,add(mul(self.four,key2),delta2))
                    alt=C.norm(self.short_loc(a,b,c,d,other),rhs)
                    a0=cancel_left(combine(flip(eq),same,alt),base,add(mul(self.four,key2),delta2))
                    keys,tag=split_digit(self.pos4,key,key2,delta,delta2,low[lane],low[other],a0)
                    if lane!=other:
                        higher=max(lane,other)
                        smaller=min(lane,other)
                        lt=next_gt(values[smaller])
                        if smaller==0:lt=pa(6)
                        for j in range(smaller+1,higher):lt=lt_trans(lt,next_gt(values[j]))
                        clash=H(flip(tag) if lane<other else tag,lt)
                        return absurd(clash,pa(15,values[smaller]),goal)
                    def pos(i,y):return add(mul(t.Y,i),y)
                    def tag0(i,y,z):return add(mul(t.Y,pos(i,y)),z)
                    outer,ff=split_digit(t.posL,tag0(i,y,z),tag0(a,b,c),f,d,lf,ld,keys)
                    inner,zz=split_digit(t.pY,pos(i,y),pos(a,b),z,c,lz,lc,outer)
                    ii,yy=split_digit(t.pY,i,a,y,b,ly,lb,inner)
                    def read(v,w,h,g):return self.short_hit(v,w,h,g,lane,u)
                    step=rw(flip(ii),lambda v:read(v,b,c,d),hit)
                    step=rw(flip(yy),lambda v:read(i,v,c,d),step)
                    step=rw(flip(zz),lambda v:read(i,y,v,d),step)
                    return rw(flip(ff),lambda v:read(i,y,z,v),step)
                return eliminate(fields,4,piece)
            return self.verify(k,u,high,bound,goal,False,witness,
                               lambda part:wrap_ex(part,[a,b,c,d],decode))
        return check(self.list_data.f,intro_all(args,pack(*(row(j) for j in range(4)))))

    def long_proof(self):
        s,C,t=self.sample,self.C,self.stages
        A,f,u,x=s.A,s.f,s.seed,V(7427)
        args=[*[(r,s.d) for r in A],(f,s.L),(u,self.P),(x,s.U)]
        bounds=given([LT(a,n) for a,n in args])
        limits=bounds[:3]
        lf,lu,lx=bounds[3:]
        room,ceiling=self.zones()
        base=le_le(room,le_le(D.in_sum(self.list_origin,mul(self.four,self.list_length)),ceiling))
        B=vs(2936,3)
        v,h=vs(2939,2)
        two=twice(W.O)
        def lane_at(A,f,b):
            key=t.key(index(A,s.d),f)
            delta=W.O if b else W.Z
            rest=add(mul(two,key),delta)
            return key,delta,rest,add(self.origin,rest)
        def row(lane):
            k=self.long_loc(A,f,u,lane)
            key,delta,rest,col=lane_at(A,f,lane)
            eq=C.norm(k,add(mul(self.P,col),u))
            bottom=le_le(D.in_sum(self.origin,rest),D.factor(C.high[3],col))
            position=right(flip(eq),le_le(bottom,D.in_sum(mul(self.P,col),u)))
            high=le_le(base,position)
            goal=self.long_hit(A,f,u,lane,x)
            branch=introduce(self.long_fields(k,x,A,f,u),lane,pair(refl(k),hyp(goal)))
            witness=put(self.long_rows(k,x),list(zip([*A,f,u],bounds)),branch)
            def decode(l0,l1,l2,lv,lh,fields):
                def piece(other,record):
                    same,reading=split(record)
                    key2,d2,rest2,col2=lane_at(B,v,other)
                    rhs=C.norm(self.long_loc(B,v,h,other),add(mul(self.P,col2),h))
                    ceq,seed=split_digit(C.high[3],col,col2,u,h,lu,lh,combine(flip(eq),same,rhs))
                    rem=cancel_left(ceq,rest,rest2)
                    bits=[at(D.zgt,W.O),next_gt(W.O)]
                    keys,tag=split_digit(bits[0],key,key2,delta,d2,bits[lane],bits[other],rem)
                    if lane!=other:
                        return absurd(H(flip(tag) if not lane else tag,pa(6)),pa(15,W.Z),goal)
                    ix,ff=split_digit(t.posL,index(A,s.d),index(B,s.d),f,v,lf,lv,keys)
                    coords=s.same_triple(A,B,limits,[l0,l1,l2],ix)
                    def read(data):return self.long_hit(data[:3],data[3],data[4],lane,x)
                    data=[*B,v,h]
                    step=reading
                    for j,e in enumerate([*coords,ff,seed]):
                        step=rw(flip(e),lambda y:read(data[:j]+[y]+data[j+1:]),step)
                        data[j]=D.data(e)[0]
                    return step
                return eliminate(fields,2,piece)
            return self.verify(k,x,high,position,goal,True,witness,
                               lambda part:wrap_ex(part,[*B,v,h],decode))
        proof=intro_all(args,intro(s.inside.f,pair(row(0),row(1))))
        return check(self.grid_rows.f,proof)

    def prepare_assignment(self,s):
        result=super().prepare_assignment(s)
        self.p,self.P,self.D=s.p,s.P,self.C.below()
        self.list_data=hyp(self.tables())
        self.grid_rows=hyp(self.long_values())
        self.short_checked=self.short_proof()
        stats('decode the four short comparisons')
        self.long_checked=self.long_proof()
        stats('decode both long comparisons')
        return result

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.list_data)
        facts.remove(self.grid_rows)
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        return cut(self.C.hp,cut(self.short_checked,cut(self.long_checked,proof)))
