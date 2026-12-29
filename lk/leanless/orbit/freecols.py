"""Preserve original free parameters when they are shared by all calls of a
particular predicate. The semantic interface of the selector is unchanged.
Every lookup still expands to ordinary declarations, quantifiers and cuts.
"""
from functools import cache
from collections import Counter, defaultdict
from leanless.orbit.packed import Ordered, one_at, W, gens


def columns(data,slots):
    # The internal arithmetic proof and each local predicate have their
    # own names. Keep a free name only if it cannot be captured here.
    forbidden=set(range(146))|set(range(1700,1706))|set(range(3906,3913))
    forbidden.update((240,241,242,280,281,282,283))
    seen=set()
    def visit(e):
        if id(e) in seen:return
        seen.add(id(e))
        if e[0]=='E':forbidden.add(data['dag'][e[1]][1][0])
        for tail in e[1:]:
            if isinstance(tail,tuple):visit(tail)
    for i,r,e,m in data['programs']:
        visit(e)
        forbidden.update(data['dag'][z][1][0] for z in (i,r))
    rows=defaultdict(list)
    for _,args in data['calls']:
        k,xs=data['entries'][args[-3:]]
        rows[k].append(xs)
    count=Counter()
    lookup=[]
    for n,program in enumerate(data['programs']):
        item={}
        for j,c in enumerate(zip(*rows[n])):
            op,fields=data['dag'][c[0]]
            if len(set(c))==1 and op=='v':
                x=fields[0]
                if x not in forbidden:item.setdefault(x,j)
        count.update(item.keys())
        lookup.append(item)
    # Reserve one shared position at a time. No predicate becomes wider.
    kept=[]
    extra=[slots-p[3] for p in data['programs']]
    for name,times in count.most_common():
        if 2*times<len(lookup):break
        diff=[e-int(name not in item) for item,e in zip(lookup,extra)]
        if min(diff)>=0:
            kept.append(name)
            extra=diff
    moves=[]
    for entry,(_,_,_,size) in zip(lookup,data['programs']):
        fixed=[entry.get(x) for x in kept]
        rest=[i for i in range(size) if i not in fixed]
        assert len(rest)+len(fixed)<=slots
        moves.append(fixed+rest+[None]*(slots-len(rest)-len(fixed)))
    return kept,moves


def reorder(moves,values,zero):
    return [values[i] if i is not None else zero for i in moves]


class Common(Ordered):
    direct=True
    def __init__(self,data,ntags,real):
        super().__init__(data,ntags,real)
        self.shared,self.layout=columns(data,self.slots)
        self.outside[5:5+len(self.shared)]=self.shared
        print('aligned',len(self.shared),'of',self.slots,flush=True)

    def coordinates(self,n,nums):
        order=self.layout[n]
        return [nums[order.index(i)] for i in range(self.programs[n][3])]

    @cache
    def order(self,n):
        c=len(self.shared)
        # Shared columns absent in this branch are padding. Set those
        # to zero first, before substituting any terms that may use them.
        missing=[6+j for j in range(c) if self.layout[n][j] is None]
        rows=[]
        for _,xs in self.data['calls']:
            *head,i,r,f=xs
            tag,fields=self.data['entries'][i,r,f]
            if n==tag:rows.append([*head,*reorder(self.layout[n],fields,0)])
        cols=list(zip(*rows))
        changed=list(range(6))+list(range(6+c,len(cols)))
        partition=[0]*len(rows)
        answer=list(missing)
        counts=[len(set(k)) for k in cols]
        while changed:
            def price(j):
                return len(set(zip(partition,cols[j]))),counts[j],bool(cols[j][0]),j
            j=min(changed,key=price)
            answer.append(j)
            changed.remove(j)
            lookup={}
            partition=[lookup.setdefault(k,len(lookup)) for k in zip(partition,cols[j])]
        return answer

    def actual(self,proof,values,depth):
        *head,i,r,f=values
        n,xs=self.data['entries'][i,r,f]
        args=[*map(self.source,head),*reorder(self.layout[n],list(map(self.source,xs)),W.Z)]
        for j,x in enumerate(self.shared):
            if self.layout[n][j] is not None:assert args[6+j]==self.var(x)
        return one_at(proof,*(args[j] for j in self.order(n)))
