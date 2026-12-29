"""Read the actual substitution arguments in a checked LK stream."""
from pathlib import Path
from array import array
import pickle
import sys
import expand
from collections import Counter


def scan(path,level=1):
    offsets=array('Q',[0])
    depths=bytearray([0])
    used=set()
    calls=[]
    graphs=[]
    with path.open('rb') as f:
        offset=0
        for line in f:
            if line[:2] in (b'0\n',b'1\n',b'+ ',b'* ',b'v '):
                offsets.append(offset)
                depths.append(0)
                if line[:2]==b'v ':used.add(int(line[2:]))
            if line[:2] in (b'R ',b'= ',b'< ',b'E ',b'| '):
                offsets.append(offset)
                op,x,y=line.split()
                depths.append(max(depths[abs(int(x))],depths[abs(int(y))]))
            if line[:2] in (b'S ',b'G ',b'su',b'wi'):
                op,*args=line.split()
                args=tuple(map(int,args))
                d=depths[abs(args[-1])]+1
                if len(op)==1:
                    offsets.append(offset)
                    depths.append(d)
                    if d==level:graphs.append((len(offsets)-1,args))
                elif d==level:calls.append((offset,args))
            offset+=len(line)
    print(len(offsets)-1,len(used),'variables,',len(calls),'leaf calls,',len(graphs),'graph declarations',flush=True)
    return offsets,used,calls,graphs


def extract(path,target,level=1):
    offsets,used,calls,graphs=scan(path,level)
    weights=set(xx[-3:] for _,xx in calls)
    roots=[x for _,args in calls+graphs for x in args]
    dag,subset=expand.slice_dag(path,offsets,roots)
    with target.open('wb') as f:pickle.dump((used,calls,graphs,dag),f)
    print(len(dag),'nodes,',len(subset),'variables,',len(weights),'distinct leaf weights',flush=True)
    print('graph tests',len(set(args[-3:] for _,args in graphs)),'free names',4096-len(used))


if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 1
    extract(Path('certs/wphp.lk'),Path('certs/large/leaf'+(str(d) if d>1 else '')+'.pkl'),d)
