"""Input tables for the writer. A template refers to its columns by index."""
from pathlib import Path


def load(path):
    dag={}
    used=set()
    programs=[]
    nodes=[None]
    calls,graphs,eq=[],[],[]
    entries={}
    def ref(i):return nodes[i] if i>0 else ('neg',nodes[-i])
    with path.open() as f:
        kind=f.readline().strip()
        for row in f:
            op,*args=row.split()
            if op=='source':
                i,s,*xs=args
                dag[int(i)]=(s,tuple(map(int,xs)))
                if s=='v':used.add(int(xs[0]))
                continue
            xs=tuple(map(int,args))
            if op=='entry':
                entries[xs[:3]]=xs[3],xs[4:]
            elif op=='eq':eq.append(xs)
            elif op in ('call','graph'):
                (calls if op=='call' else graphs).append((xs[0],xs[1:]))
            elif op=='program':
                a,b,c,m=xs
                programs.append((a,b,ref(c),m))
            elif op in ('slot','fixed','v'):nodes.append((op,xs[0]))
            elif op in ('S','E'):nodes.append((op,xs[0],*map(ref,xs[1:])))
            else:
                assert op in ('R','=','<','|','+','*'),op
                nodes.append((op,*map(ref,xs)))
    return dict(dag=dag,used=used,programs=programs,calls=calls,graphs=graphs,eq=eq,entries=entries,kind=kind)


def list_plan(folder):
    specs=[]
    for row in (folder/'plan.txt').read_text().splitlines():
        c,n,s=row.split()
        specs.append((c,int(n),int(s)))
    return specs
