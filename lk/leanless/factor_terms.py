"""Refine term abstractions when every instance has an identical operation.
The existing proof must still replay, including arbitrary term substitutions.
"""
import sys,pickle
import resource
from pathlib import Path
from leanless.catalog import Catalog
from leanless.adapter import equations
from collections import Counter

class Fine(Catalog):
    factor_terms=True


def classify(out,first,stop):
    entries={}
    sizes=[]
    used=set()
    ids_by_level={}
    for i in range(1,stop+1):
        cat=Path('certs/large') / ('catalog'+(str(i) if i>1 else '')+'.pkl')
        if i<first:
            with cat.open('rb') as f:data=pickle.load(f)
        else:
            src=out/f'leaf{i}.pkl' if i>3 else Path('certs/large')/('leaf'+(str(i) if i>1 else '')+'.pkl')
            c=Fine(src,{'entries':entries})
            c.verify()
            assert all(sizes[data[0]]==len(data)-8 for op,data in c.dag.values() if op=='S')
            c.signatures.clear()
            c.groups.clear()
            c.shape.cache_clear()
            data=c.__dict__
            del c
            with (out/f'catalog{i}.pkl').open('wb') as f:pickle.dump(data,f)
            ids_by_level[i]={x for x,_ in data['graphs']}
        for k,(j,xs) in data['entries'].items():
            assert k not in entries
            entries[k]=(len(sizes)+j,xs)
        sizes.extend(a[-1] for a in data['programs'])
        print('level',i,'slots',max(a[-1] for a in data['programs']),'tags',len(data['programs']),
              'MiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
        del data
    if ids_by_level:
        joint=list(equations('certs/wphp.lk',set.union(*ids_by_level.values())))
        for i,ids in ids_by_level.items():
            eq=[t for t in joint if abs(t[-1]) in ids]
            with (out/f'eqs{i}.pkl').open('wb') as f:pickle.dump(eq,f)
            print(i, len(eq),'transports',flush=True)

if __name__=='__main__':
    sys.setrecursionlimit(50000)
    classify(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
