"""Use R(x,h) itself for x < 2n and reserve R(2n + t,h) for table t.
Build the old generators in this address space, before importing them.
Only the writer's constructors are configured. The checkers are unchanged.
"""
import sys
import write as W


def main(directory,path,extend=None,finalize=None):
    raw=W.R
    def table(t,h):
        n=W.V(7663)
        return raw(W.add(W.add(n,n),t),h)
    # This file is a standalone entry point. Every imported proof writer
    # sees the same interpretation of its table calls throughout the run.
    W.R=table
    from actual_cells import Actual, Applied
    from padded_rows import Padding
    from short import (export, close, pack, vs, given, some, conj, put,
                       intro_all, prove_by_contra, lt_trans, pa, check)
    from write import V, LT, EQ, Ball, Bex, hyp, gen, inst, get, give, cut, intros

    class Pigeons(Padding):
        def edge(self,i,h):return raw(i,h)

    class WithInput(Applied):
        def discharge(self,fn):
            result=gen(V(7663),super().discharge(fn))
            return result if finalize is None else finalize(self,result)

    parent=extend(Actual) if extend else Actual

    class Direct(parent):
        def make_cells(self):
            f=super().make_cells()
            f.pad=Pigeons(self.C,f.n,f.M,f.N)
            return f

        def all_args(self):
            args=super().all_args()
            args.remove(self.cells.n)
            args.remove(self.cells.offset)
            return args

        def guards(self):
            args=super().guards()
            args.remove(self.cells.pad.pos)
            return args

        def input(self):
            p=self.cells.pad
            x,z,y=vs(142,3)
            return Ball(x,p.m,Bex(y,p.n,raw(x,y)))

        def collision(self):
            p=self.cells.pad
            x,z,y=vs(142,3)
            body=conj(raw(x,y),raw(z,y),-EQ(x,z))
            return some([(x,p.m),(z,p.m),(y,p.n)],body)

        def criteria(self):
            args=super().criteria()
            p=self.cells.pad
            assert args[-2:]==[p.total,p.disjoint]
            return [*args[:-2],p.pos,hyp(self.input())]

        def complete(self,proof):
            p=self.cells.pad
            contradiction=super().complete(proof)
            i,j,h=vs(7630,3)
            li,lj,lh=given([LT(i,p.m),LT(j,p.m),LT(h,p.n)])
            target=Bex(h,p.n,raw(i,h))
            available=inst(hyp(self.input()),i,li)
            one=get(available,h,lambda bound,hit:give(target,h,bound,hit))
            total=intro_all([(i,p.m)],one)
            a,b,ne=given([raw(i,h),raw(j,h),-EQ(i,j)])
            goal=self.collision()
            hit=put(goal,[(i,li),(j,lj),(h,lh)],pack(a,b,ne))
            same=prove_by_contra(ne.f,hit,hyp(-goal))
            disjoint=intro_all([(i,p.m),(j,p.m),(h,p.n)],intros([a.f,b.f],same))
            bad=cut(check(p.total.f,total),cut(check(p.disjoint.f,disjoint),contradiction))
            return prove_by_contra(-goal,bad,pa(15,W.Z))

    def prove(C):
        t=Direct(C)
        return close(t.all_args(),t.guards(),pack(*t.shown(),t.conflict()))

    export(prove,directory,path,sums=WithInput)


if __name__=='__main__':main(*sys.argv[1:])
