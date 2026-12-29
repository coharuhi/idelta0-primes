"""Read the actual bounded graph from the weight goal supplied by the replay."""
from functools import lru_cache
from pathlib import Path
import sys
def graph(path):
    nodes=[None]
    calls=[0]
    for line in Path(path).read_text('ascii').splitlines():
        op,*fields=line.split()
        a=list(map(int,fields))
        if op=='goal':
            f=a[0]
            break
        nodes.append((op,*a))
        calls.append(int(op=='R')+sum(calls[abs(x)] for x in a if op!='v'))
    def step(f,n,sign=-1):
        for _ in range(n):f=sign*nodes[abs(f)][2]
        return f
    # Three params, seven hypotheses, three local witnesses, two conjuncts.
    a=step(f,3)
    b=step(a,3 if Path(path).name=='count.goal' else 7,1)
    for _ in range(3):b=step(b,2)
    sums=step(b,2)
    facts=step(step(sums,1),1,1)
    total=-nodes[-facts][1]
    result=step(step(total,1),2)
    return nodes,calls,result


def details(path):
    nodes,counts,f=graph(path)
    cnt=[]
    def visit(g,bound=(),depth=0):
        op,*args=nodes[abs(g)]
        if not counts[abs(g)]:return
        cnt.append(op)
        if op=='E':
            visit(args[1],bound+(nodes[args[0]][1],),depth+1)
        elif op=='R':
            print('R',*[nodes[abs(z)] for z in args],'depth',depth,
                  'scopes',len(bound),len(set(bound)),'inner',bound[-9:])
        else:
            assert op=='|'
            for x in args:visit(x,bound,depth+1)
    from collections import Counter
    visit(f)
    print(Counter(cnt))
if __name__=='__main__':details(sys.argv[1])
