"""Measure the number of literal wide weight templates needed at depth four.

Run from lk/ with the original certs/wphp.lk and the three short catalogs.
The temporary data is local, is never loaded from another user and has no
role in the trusted checker.
"""
from pathlib import Path
import tempfile,sys
import pickle
from collections import Counter

import expand
from leanless.scan import scan
from leanless.catalog import Catalog


class Factored(Catalog):
    factor_terms=True


def profile():
    sys.setrecursionlimit(50000)
    path=Path('certs/wphp.lk')
    offsets,used,calls,graphs=scan(path,4)
    with path.open('rb') as src:
        def iswide(pos):
            src.seek(pos)
            return src.read(2) in (b'G ',b'wi')
        calls=[(p,xs) for p,xs in calls if iswide(p)]
        graphs=[(i,xs) for i,xs in graphs if iswide(offsets[i])]
    print(len(calls),'wide laws',len(graphs),'graph declarations',flush=True)
    roots=[x for _,row in calls+graphs for x in row]
    dag,subset=expand.slice_dag(path,offsets,roots)
    print(len(dag),'nodes,',len(subset),'variables',flush=True)
    assert not any(t=='G' for t,_ in dag.values())
    entries={}
    sizes=[]
    for number in ('','2','3'):
        with open('certs/large/catalog'+number+'.pkl','rb') as f:cat=pickle.load(f)
        for k,(i,xs) in cat['entries'].items():
            assert k not in entries
            entries[k]=(len(sizes)+i,xs)
        sizes.extend(a[-1] for a in cat['programs'])
        del cat
    with tempfile.TemporaryDirectory(dir='/tmp') as tmp:
        target=Path(tmp)/'wide.pkl'
        with target.open('wb') as f:pickle.dump((used,calls,graphs,dag),f)
        del dag
        c=Factored(target,{'entries':entries})
    assert all(sizes[data[0]]==len(data)-8 for op,data in c.dag.values() if op=='S')
    c.verify()
    for name,rows in [('laws',calls),('graphs',graphs)]:
        print(name, 'applications per template', sorted(Counter(c.entries[xs[-3:]][0] for _,xs in rows).items()))
    print('template, slots, distinct weights, law weight references')
    for tag,(_,_,_,sz) in enumerate(c.programs):
        print(tag,sz,sum(v[0]==tag for v in c.entries.values()),
              sorted({xs[-1] for _,xs in calls if c.entries[xs[-3:]][0]==tag}))


if __name__=='__main__':profile()
