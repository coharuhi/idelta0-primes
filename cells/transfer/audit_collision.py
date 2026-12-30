"""Check the exact WPHP matrix and the separation of input and table rows.
The shared statement grammar uses virtual table indices. Undo the translation
only after checking its syntax. A reserved marker distinguishes input atoms.
"""
from functools import lru_cache
from pathlib import Path
import sys
from audit_actual_cells import Audit as Previous


class Audit(Previous):
    def parameters(self):
        names=super().parameters()
        names.remove(self.cells.n)
        names.remove(self.cells.offset)
        return names

    def inputs(self):
        args=super().inputs()
        assert args[-2]==self.lt(self.zero,self.cells.n)
        return [*args[:-2],args[-1]]

    def check(self,path):
        n=self.cells.n
        x,z,y=self.variables(142,3)
        m=self.double(n)
        def edge(v):return self.mk('R',v,y)
        total=self.every(x,m,self.some(y,n,edge(x)))
        both=self.conj(edge(x),edge(z),-self.eq(x,z))
        hit=self.some(x,m,self.some(z,m,self.some(y,n,both)))
        self.wphp=self.close([],[self.lt(self.zero,n),total],hit)
        original=super().read(Path(__file__).resolve().parents[2]/'lk/certs/wphp.goal')
        assert self.wphp==self.change(self.body(original),{self.var(original):n})
        self.goal_path=Path(path)
        super().check(path)

    def read(self,path):
        formula=super().read(path)
        if Path(path)!=getattr(self,'goal_path',None):return formula
        n,marker=self.cells.n,self.cells.offset
        i,h=self.variables(7634,2)
        assert self.var(formula)==n
        base=self.double(n)
        # Input atoms outside the final matrix occur only in padding.
        # The marker is absent in the source even as a bound variable.
        @lru_cache(None)
        def undo(k):
            if k<0:return -undo(-k)
            if k==self.wphp:return k
            op,*args=self.nodes[k]
            if op=='v':
                assert k!=marker
                return k
            if op=='E':assert args[0]!=n
            if op=='R':
                a,b=args
                if (a,b)==(i,h):return self.mk('R',self.add(marker,i),h)
                assert self.nodes[a][:2]==('+',base),'unshifted table'
                return self.mk('R',undo(self.nodes[a][2]),undo(b))
            result=self.mk(op,*map(undo,args))
            assert result!=self.wphp,'WPHP matrix must be present before translation'
            return result
        return undo(self.body(formula))

    def claim(self,part):
        row,score,_,rest=self.public(part)
        needs=self.needs(row)
        tests=self.word_inputs(score)
        assert tests[-2:]==self.cells.pad.inputs()[2:]
        assumed=[*needs,*tests[:-2]]
        assert rest==self.close([],assumed,self.wphp)
        assert self.bounded[abs(rest)]
        print('Table indices start at 2n. Exact free-R WPHP matrix under the local hypotheses confirmed.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    Audit().check(sys.argv[1])
