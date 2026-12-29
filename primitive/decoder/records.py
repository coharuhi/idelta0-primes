"""An example for the two local grids of Sections 7 and 8.
A predictor is halfway between two rows. At threshold one half the
two good readings meet at a different point in each slot. This is a
finite test of the proposed instantiation only, with no verifier role.
"""
from itertools import product
if __package__:
    from .wordtest import field
else:
    from wordtest import field


def check_table(rows,weights,target,K,signs):
    size=len(weights)
    n=len(target)
    assert len(rows)==size
    index=range(size)
    # A packed bit is a minus sign for sign rows, a one for graphs.
    def overlap(a,b):
        if signs:return n-2*(a^b).bit_count()
        return (a&b).bit_count()
    H=[[overlap(a,b) for b in rows] for a in rows]
    assert all(min(r)>=0 and sum(r)<=K for r in H)
    A=[0]
    for w in weights:A.append(A[-1]+w*w)
    # Every mixed increment is formed from the unnormalized overlaps.
    costs=[[(0,0,0)]*(size+1)]
    for i in index:
        row=[(0,0,0)]
        a=weights[i]
        for j in index:
            b=weights[j]
            h=H[i][j]
            delta=[a*a*h,b*b*h,a*b*h]
            z=tuple(delta[l]+row[-1][l]+costs[i][j+1][l]-costs[i][j][l] for l in range(3))
            assert z[0]-costs[i][j+1][0]<=K*(A[i+1]-A[i])
            assert z[1]-row[-1][1]<=K*(A[j+1]-A[j])
            row.append(z)
        costs.append(row)
    # Compute the vector independently, with direct integer coordinates.
    Y=[0]*n
    for v,w in zip(rows,weights):
        if not w:continue
        chars=v.to_bytes((n+7)//8,'little')
        for k in range(n):
            x=(chars[k>>3]>>(k&7))&1
            Y[k]+=w*(1-2*x if signs else x)
    a=b=c=d=0
    for x,y in zip(Y,target):
        a+=x*x;b+=y*y
        if x*y>=0:c+=x*y
        else:d-=x*y
        assert (c-d)**2<=a*b
    assert a==costs[-1][-1][2]<=K*A[-1]
    assert (c-d)**2<=b*K*A[-1]
    return A[-1],c-d,b


def run():
    p=64
    F=range(p)
    mul,_=field(p,67)
    L,d,Q,S=2,1,2,2
    s=S*p*p
    assert 2*L*L*d*Q**2<p
    # Degree one polynomial rows (X,1) and (0,X).
    truth=[list(F),[1]*p]
    other=[[0]*p,list(F)]
    mask=[sum((mul[u][v]&1)<<u for u in F) for v in F]
    coeffs=list(product(F,repeat=2))
    words=[[a^mul[b][x] for x in F] for a,b in coeffs]
    basis=[sum(mask[w]<< (j*p) for j,w in enumerate(word)) for word in words]
    assert len(set(basis))==p*p
    tables=[[],[]]
    energies=[[],[]]
    for x in F:
        v,w=(basis[P[0][x]*p+P[1][x]] for P in [truth,other])
        # Numerator for g=(H_v+H_w)/2, denominator S=2.
        g=[2-2*(((v>>j)&1)+((w>>j)&1)) for j in range(p*p)]
        scores=[2*p*p-2*((h^v).bit_count()+(h^w).bit_count()) for h in basis]
        assert Q*scores[truth[0][x]*p+truth[1][x]]>=s
        for i in range(L):
            choose=[None]*p
            for j,cc in enumerate(coeffs):
                z=cc[i]
                if choose[z] is None or scores[j]>scores[choose[z]]:choose[z]=j
            weights=[max(0,scores[j]) for j in choose]
            vals=[basis[j] for j in choose]
            A,corr,norm=check_table(vals,weights,g,L*p*p,True)
            assert A==corr and norm*p*p<=s*s and A<=L*s*s
            tables[i].append(weights)
            energies[i].append(A)
    W=[[0]*(p+1)]
    for i in range(L):
        score=[z for block in tables[i] for z in block]
        def correlation(u):return sum(col[y] for col,y in zip(tables[i],u))
        good=[u for u in words if Q*correlation(u)>=p*s]
        assert truth[i] in good and other[i] in good
        rows=[]
        m=e=b=0
        bad=[]
        charge=[0]
        for x in F:
            rival=next((u for u in good if u!=truth[i] and u[x]==truth[i][x]),None)
            if rival is None:rows.append(0)
            else:
                bad.append(x)
                m+=1
                e+=correlation(rival)
                rows.append(sum(1<<(j*p+y) for j,y in enumerate(rival)))
            b+=energies[i][x]
            assert m*p*s<=Q*e and b<=L*(x+1)*s*s
            charge.append(W[-1][x+1]+m)
            assert charge[-1]-charge[-2]-W[-1][x+1]+W[-1][x]==int(rival is not None)
        assert check_table(rows,list(map(int,map(bool,rows))),score,2*d*p,False)==(m,e,b)
        assert bad==[i]
        W.append(charge)
        print('slot',i,'good words',len(good),'bad points',bad,'energy',b)
    clear=[x for x in F if W[L][x]==W[L][x+1]]
    assert clear==list(range(2,p))
    print('GF(64), 128 sign tables, two graph tables, common points',len(clear),'of',p)


if __name__=='__main__':run()
