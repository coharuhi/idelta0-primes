"""Find the sublanguage of graphs whose entire construction uses short sums."""
from pathlib import Path
from array import array
import pickle
import expand

def split(path,start,stop,root):
    offsets=array('Q',[0])
    depths=bytearray([0])
    used=set()
    calls={i:[] for i in range(start,stop+1)}
    graphs={i:[] for i in calls}
    with path.open('rb') as f:
        offset=0
        for line in f:
            op=line[:2]
            if op in (b'0\n',b'1\n',b'+ ',b'* ',b'v '):
                offsets.append(offset)
                depths.append(0)
                if op==b'v ':used.add(int(line[2:]))
            elif op in (b'R ',b'= ',b'< ',b'E ',b'| '):
                offsets.append(offset)
                _,x,y=line.split()
                depths.append(max(depths[abs(int(x))],depths[abs(int(y))]))
            elif op in (b'S ',b'G ',b'su',b'wi'):
                typ,*args=line.split()
                args=tuple(map(int,args))
                d=min(255,depths[abs(args[-1])]+1) if typ in (b'S',b'sum') else 255
                if len(typ)==1:
                    offsets.append(offset)
                    depths.append(d)
                    if d in calls:graphs[d].append((len(offsets)-1,args))
                elif d in calls:calls[d].append((offset,args))
            offset+=len(line)
    for i in calls:
        roots=[x for _,args in calls[i]+graphs[i] for x in args]
        dag,subset=expand.slice_dag(path,offsets,roots)
        with (root/f'leaf{i}.pkl').open('wb') as f:pickle.dump((used,calls[i],graphs[i],dag),f)
        print(i, len(calls[i]),'applications',len(graphs[i]),'graphs',len(dag),'nodes,',len(subset),'variables',flush=True)
        del dag

if __name__=='__main__':
    import sys
    root=Path(sys.argv[1])
    root.mkdir(exist_ok=True,parents=True)
    split(Path('certs/wphp.lk'),int(sys.argv[2]),int(sys.argv[3]),root)
