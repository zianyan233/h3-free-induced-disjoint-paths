"""Independent expanded-graph/interface audit. No solver or internal joins map used."""
from collections import Counter
from itertools import product
import json
from folded import build, cases

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")

def audit(F):
    E=build(F)[0]
    site={v for v in E if not v.startswith('thread:')}
    Y=set(E)-site
    near={y for y in Y if E[y]&site}
    assert all(u not in E[u] and all(u in E[v] for v in E[u]) for u in E)
    assert all(len(E[y])==2 for y in Y)
    assert all(len(E[y]&site)==1 and not E[y]&near for y in near)
    centers={v for v in site if len(E[v]&site)>=2}
    assert all(not E[v]&centers for v in centers)
    assert max(map(len,E.values()))==5
    assert {v for v in E if len(E[v])==1}=={'s:1','s:2','s:3','t'}
    # Recover every chain without accessing labels of internal indices.
    long={v:set() for v in site}
    short={v:E[v]&site for v in site}
    interiors=set()
    for z in Y-near:
        i,j=E[z]
        assert i in near and j in near and not {i,j,z}&interiors
        interiors.update((i,j,z))
        a,=E[i]-{z}
        b,=E[j]-{z}
        assert a!=b and b not in long[a] and b not in short[a]
        long[a].add(b)
        long[b].add(a)
    assert interiors==Y
    # Canonical order by last occurrence, as in List.dedup.
    last={abs(y):(t,j) for t,c in enumerate(F) for j,y in enumerate(c)}
    A=sorted(last,key=last.get)
    n,m=len(A),len(F)
    C=12*n+15*m
    assert len(site)==6*C+6*n+5*m+4
    assert len(Y)==3*(81*n+97*m+2)
    assert sum(map(len,short.values()))==2*(3*C-n)
    assert len(E)==321*n+386*m+10
    assert sum(map(len,E.values()))==2*(359*n+433*m+8)
    # Check the interface one vertex at a time; every vertex and port covered.
    checked=set()
    def verify(x,threads,contacts=()):
        assert x in site and x not in checked
        assert long[x]==set(threads) and len(threads)==len(long[x]),(x,threads,long[x])
        assert short[x]==set(contacts) and len(contacts)==len(short[x]),(x,contacts,short[x])
        checked.add(x)
    I=(1,2,3)
    for i in I:
        verify(f's:{i}',[f'in:{A[0]}:{i}'])
    for h,x in enumerate(A):
        # Each signed occurrence has its own four guards before the hub.
        cols=[]
        for a in (x,-x):
            for t,c in enumerate(F):
                for j,y in enumerate(c):
                    if y==a:
                        cols.extend((a,k) for k in (3,1,3,2))
                        cols.append((a,f'H:{t}:{j}'))
            cols.extend((a,k) for k in (3,1,3,2,3,1))
        W=len(cols)
        for i in I:
            pred=f's:{i}' if h==0 else f'out:{A[h-1]}:{i}'
            succ=(f'in:{A[h+1]}:{i}' if h+1<n else
                  'e:0' if i==3 else f'out:{x}:{3-i}')
            verify(f'in:{x}:{i}',[pred,f'r:{x}:{i}:0',f'r:{-x}:{i}:0'])
            verify(f'out:{x}:{i}',[succ,f'r:{x}:{i}:{W-1}',f'r:{-x}:{i}:{W-1}'])
            for a in (x,-x):
                for p,(s,k) in enumerate(cols):
                    left=f'r:{a}:{i}:{p-1}' if p else f'in:{x}:{i}'
                    right=f'r:{a}:{i}:{p+1}' if p+1<W else f'out:{x}:{i}'
                    contacts=[]
                    if isinstance(k,str):
                        if a==s:contacts=[k]
                    elif a==s and i==k:
                        contacts=[f'r:{-s}:{j}:{p}' for j in I if p+1<W or j!=2]
                    elif a==-s and (p+1<W or i!=2):
                        contacts=[f'r:{s}:{k}:{p}']
                    verify(f'r:{a}:{i}:{p}',[left,right],contacts)
        for p,(s,k) in enumerate(cols):
            if isinstance(k,str):
                t=k.split(':')[1]
                verify(k,[f'e:{t}',f'f:{t}'],[f'r:{s}:{i}:{p}' for i in I])
    for t in range(m):
        H=[f'H:{t}:{j}' for j in range(3)]
        verify(f'e:{t}',H+[f'f:{t-1}' if t else f'out:{A[-1]}:3'])
        verify(f'f:{t}',H+[f'e:{t+1}' if t+1<m else 't'])
    verify('t',[f'f:{m-1}'])
    assert checked==site
    return Counter(graphs=1,sites=len(site),threads=len(Y)//3,star_edges=sum(map(len,short.values()))//2,
                   vertices=len(E),edges=sum(map(len,E.values()))//2)

def suite():
    data=Counter()
    for F in cases():data.update(audit(F))
    extra=Counter()
    for w in product((-37,53,-53,37),repeat=3):
        extra.update(audit(((91,-411,53),w,(37,-91,-53),(-411,37,-411))))
    return dict(standard=data,reordered=extra)

if __name__=='__main__':
    print(json.dumps(suite(),sort_keys=True,indent=2))

