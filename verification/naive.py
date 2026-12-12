#!/usr/bin/env python3
"""Counterexample to a naive two-index gadget; includes generic finite checks."""
from collections import defaultdict
from itertools import product
from json import dumps

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

def node(kind,*args):
    return kind+":"+":".join(map(str,args))

def build(clauses,k):
    variables=sorted({abs(l) for c in clauses for l in c})
    assert variables and k>=2 and 0 not in variables and all(len(c)==3 for c in clauses)
    words={}
    ends={}
    hubs={}
    adj=defaultdict(set)
    joins={}
    def add(a,b):
        assert a!=b and b not in adj[a]
        adj[a].add(b);adj[b].add(a)
    def connect(a,b,short=False):
        assert (a,b) not in joins
        ll=[a,b] if short else [a]+[node("thread",len(joins),i) for i in range(3)]+[b]
        joins[a,b]=ll;joins[b,a]=ll[::-1]
        for v,w in zip(ll,ll[1:]):add(v,w)
    strand=range(1,k+1)
    for x in variables:
        word=[]
        for s in (x,-x):
            g=[("G",s,i) for i in strand]
            word.extend(g)
            for n,C in enumerate(clauses):
                for j,l in enumerate(C):
                    if l==s:
                        z=(n,j)
                        hubs[z]=node("H",*z)
                        word.append(("H",s,z));word.extend(g)
        words[x]=word
        for i in strand:
            for a in (x,-x):
                prev=node("in",x,i)
                for p,(kind,s,t) in enumerate(word):
                    label=node("r",a,i,p)
                    connect(prev,label)
                    if kind=="G" and a==-s:connect(node("r",s,t,p),label,True)
                    if kind=="H" and a==s:connect(hubs[t],label,True)
                    prev=label
                connect(prev,node("out",x,i))
    for i in strand:
        prev=node("s",i)
        for x in variables:
            connect(prev,node("in",x,i));prev=node("out",x,i)
        connect(prev,node("t",i) if i!=k else "y")
    prev="y"
    for n,C in enumerate(clauses):
        u,v=node("e",n),node("f",n)
        connect(prev,u)
        for j in range(3):connect(u,hubs[n,j]);connect(hubs[n,j],v)
        prev=v
    connect(prev,node("t",k))
    return dict(adj),joins,words,hubs

def no_H3(adj):
    # Stronger: there is no 3-edge simple path between branch vertices whatsoever.
    checked=0
    for a in adj:
        if len(adj[a])<3:continue
        for b in adj[a]:
            for c in adj[b]-{a}:
                for d in adj[c]-{a,b}:
                    assert len(adj[d])<=2
                    checked+=1
    return checked

def truth(clauses):
    V=sorted({abs(l) for c in clauses for l in c})
    for signs in product((1,-1),repeat=len(V)):
        true={s*x for s,x in zip(signs,V)}
        if all(any(l in true for l in c) for c in clauses):yield true

def verify(adj,joins,paths):
    used=set();out=[];probes=0
    for i,path in enumerate(paths,1):
        pp=[path[0]]
        for a,b in zip(path,path[1:]):pp.extend(joins[a,b][1:])
        assert pp[0]==node("s",i) and pp[-1]==node("t",i)
        current=set(pp)
        assert len(current)==len(pp) and not used & current
        for j,x in enumerate(pp):
            assert not used & adj[x],(i,x,adj[x]&used)
            assert (adj[x]&current)==set(pp[max(0,j-1):j]+pp[j+1:j+2]),(i,x,adj[x]&current)
            probes+=len(adj[x])
        used.update(pp)
        out.append(pp)
    return out,probes

def two_strand_failure():
    F=((1,1,1),(-1,-1,-1),(-2,-2,-2))
    assert not list(truth(F))
    adj,joins,words,hubs=build(F,2)
    first=words[1].index(("H",1,(0,0)))
    third=words[1].index(("H",1,(0,2)))
    last=words[2].index(("H",-2,(2,2)))
    def rail(s,i,u,v):
        return [node("r",s,i,p) for p in range(u,v)]
    # First jumps from the first occurrence into the first entrance and out the
    # third occurrence, switching indices. Second leaks to the final clause.
    q1=([node("s",1),node("in",1,1)]+rail(1,1,0,first+1)
        +[hubs[0,0],node("e",0),hubs[0,2]]+rail(1,2,third,len(words[1]))
        +[node("out",1,2),node("in",2,2)]+rail(-2,2,0,last)
        +rail(2,1,last-1,len(words[2]))+[node("out",2,1),node("t",1)])
    q2=([node("s",2),node("in",1,2)]+rail(1,2,0,first)
        +rail(-1,2,first-1,third+2)+rail(1,1,third+1,len(words[1]))
        +[node("out",1,1),node("in",2,1)]+rail(-2,1,0,last+1)
        +[hubs[2,2],node("f",2),node("t",2)])
    paths,probes=verify(adj,joins,[q1,q2])
    return {"formula":F,"satisfying":0,"vertices":len(adj),"edges":sum(map(len,adj.values()))//2,
            "no_H3_path_checks":no_H3(adj),"compressed_paths":[q1,q2],
            "path_vertices":list(map(len,paths)),"incidences":probes}

if __name__=="__main__":
    print(dumps(two_strand_failure(),sort_keys=True))
