"""Evaluate the edited columns into a single positive slice code.
The decoder tests just its own block, without access to the chosen edit."""
from canonical_edit import Representative,canonical
from field_blocks import Blocks,split_digit,first_unique,iff
from column_room import next_slots
from choose_edit import first
from neighbours import together,reverse
from short import *


class PackedRows:
    def valid_column(self,a):
        return canonical(self.sample.bits,self.C.codes,next_slots(V(8163)),self.big.width(),a)

    def evaluated(self,a,y,i):
        return R(add(self.fit_base,add(mul(a,self.p),y)),i)

    def slice_bit(self,j,u,i):
        return self.sample.bits.bit(self.C.codes,u,add(mul(self.big.width(),j),i))

    def fit(self,j,a,y,u):
        i=V(3027)
        hit=iff(self.slice_bit(j,u,i),self.evaluated(a,y,i))
        return AND(self.valid_column(a),Ball(i,self.big.width(),hit))

    def selected_bit(self,y,j,i):
        a=V(3028)
        return Bex(a,self.C.codes,AND(self.desired(j,a),self.evaluated(a,y,i)))

    def blocks(self,y):
        return Blocks(self.sample.b,self.sample.bits,self.cols,self.big.width(),self.big.L,
                      self.C.codes,lambda j,i:self.selected_bit(y,j,i))

    def slice_code(self,y,u):
        a=V(3008)
        def good(x):return AND(LT(W.Z,x),self.blocks(y).packed(x))
        return AND(good(u),-Bex(a,u,good(a)))

    def long_target(self,o,u):
        k,y=vs(3029,2)
        return every([(k,self.C.codes),(y,self.p)],IF(EQ(o,self.long_offset(k,y)),self.slice_code(y,u)))

    def long_facts(self):
        k,y=vs(6420,2)
        facts=Ball(y,self.p,self.target_facts(self.long_offset(k,y)))
        return Ball(k,self.C.codes,IF(self.long(k),facts))

    def same_slice(self,k,y,h,z,ly,lz,match):
        C,p=self.C,self.p
        base=twice(mul(self.T0,C.codes))
        def digit(k,y):return add(mul(k,p),y)
        def loc(k,y):return add(base,digit(k,y))
        prods=cancel_left(match,mul(self.stride,loc(k,y)),mul(self.stride,loc(h,z)))
        pos=self.addresses.pr
        eq=D.anti(cancel_times(pos,same_le(prods)),cancel_times(pos,same_le(flip(prods))))
        inner=cancel_left(eq,digit(k,y),digit(h,z))
        def rev(k,y):return add(mul(p,k),y)
        ready=combine(C.norm(rev(k,y),digit(k,y)),inner,C.norm(digit(h,z),rev(h,z)))
        return split_digit(self.C.high[2],k,h,y,z,ly,lz,ready)[1]

    def put_long(self,k,y,u,ly,code):
        o=self.long_offset(k,y)
        h,z=vs(3029,2)
        lz,match=given([LT(z,self.p),EQ(o,self.long_offset(h,z))])
        eq=self.same_slice(k,y,h,z,ly,lz,match)
        same=rw(eq,lambda s:self.slice_code(s,u),code)
        later=intro_all([(h,self.C.codes),(z,self.p)],intro(match.f,same))
        i=V(8177)
        li,where=given([LT(i,self.T0),self.addresses.inside(o,i)])
        blocked=absurd(self.addresses.below(i,li,where),self.addresses.long(k,self.p,y),self.at_key(i,u))
        earlier=intro_all([(i,self.T0)],intro(where.f,blocked))
        return check(self.target(o,u),pair(earlier,intro(self.addresses.later(o),later)))

    def link_long(self):
        k,y=vs(6420,2)
        u=V(3031)
        lk,tag,ly=given([LT(k,self.C.codes),self.long(k),LT(y,self.p)])
        required=inst(use(inst(hyp(self.long_facts()),k,lk),tag),y,ly)
        def found(lu,data,least):
            ref=self.put_long(k,y,u,ly,pair(data,least))
            pos=proj(data,0)
            rules=apply(inst(required,u,lu),pos,ref)
            return give(self.link(self.long_offset(k,y)),u,lu,pack(pos,ref,rules))
        blocks=self.blocks(y)
        shape=mul(self.cols,blocks.v)
        room=L(self.C.norm(shape,blocks.end),hyp(LT(shape,self.big.L)))
        one=first(cut(room,blocks.build()),u,found)
        all_y=intro_all([(y,self.p)],one)
        proof=intro_all([(k,self.C.codes)],intro(tag.f,all_y))
        return check(self.value_links()[1].f,proof)

    def fixed(self):
        k,j,a,y,u=vs(6484,5)
        U=self.C.codes
        args=[(k,U),(j,self.cols),(a,U),(y,self.p),(u,U)]
        lk,lj,la,ly,lu=given([LT(x,n) for x,n in args])
        o=self.long_offset(k,y)
        ref,target=given([self.desired(j,a),self.target(o,u)])
        later=use(proj(target,1),self.addresses.long(k,self.p,y))
        code=use(many(later,(k,lk),(y,ly)),refl(o))
        i,b=V(3027),V(3032)
        li=hyp(LT(i,self.big.width()))
        raw=many(parts(code,[0,1]),(j,lj),(i,li))
        at_i=self.evaluated(a,y,i)
        cell=self.selected_bit(y,j,i)
        def read(_,data):
            other,value=split(data)
            eq=first_unique(b,a,other,ref)
            return rw(eq,lambda v:self.evaluated(v,y,i),value)
        forward=get(hyp(cell),b,read)
        back=give(cell,a,la,pair(ref,hyp(at_i)))
        both=together(raw,pair(intro(cell,forward),intro(at_i,back)))
        valid=Representative(self.long_edit).prove(j,a,ref)
        fit=pair(valid,intro_all([(i,self.big.width())],both))
        proof=intro_all(args,intros([self.long(k),ref.f,target.f],fit))
        return check(self.constraints()[1].f,proof)

    def criteria(self):
        facts=super().criteria()
        facts.remove(self.constraints()[1])
        facts[facts.index(self.value_links()[1])]=hyp(self.long_facts())
        return facts

    def complete(self,proof):
        proof=super().complete(proof)
        result=cut(self.link_long(),cut(self.fixed(),proof))
        stats('pack all evaluated columns and identify the block at every long address')
        return result
