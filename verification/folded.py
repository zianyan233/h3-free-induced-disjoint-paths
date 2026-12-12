#!/usr/bin/env python3
"""Exact folded construction, full graph checks and independent SAT comparison."""
from collections import defaultdict
from itertools import combinations,combinations_with_replacement,product
from ctypes import CDLL,c_char_p,c_void_p
from ctypes.util import find_library
from json import dumps
from naive import no_H3,truth,two_strand_failure

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

def node(kind,*args):
    return kind+":"+":".join(map(str,args))

def build(clauses):
    k=3
    # Canonical order: List.dedup keeps the last occurrence of each name.
    variables=list(reversed(dict.fromkeys(abs(l) for c in reversed(clauses) for l in reversed(c))))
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
    strand=(1,2,3)
    for x in variables:
        word=[]
        for s in (x,-x):
            u=[("G",s,i) for i in (3,1,3,2)]
            word.extend(u)
            for n,C in enumerate(clauses):
                for j,l in enumerate(C):
                    if l==s:
                        z=(n,j)
                        hubs[z]=node("H",*z)
                        word.append(("H",s,z));word.extend(u)
            word.extend([("G",s,3),("G" if s>0 else "X",s,1)])
        words[x]=word
        for i in strand:
            for a in (x,-x):
                prev=node("in",x,i)
                for p,(kind,s,t) in enumerate(word):
                    label=node("r",a,i,p)
                    connect(prev,label)
                    if a==-s and (kind=="G" or (kind=="X" and i!=2)):
                        connect(node("r",s,t,p),label,True)
                    if kind=="H" and a==s:connect(hubs[t],label,True)
                    prev=label
                connect(prev,node("out",x,i))
    for i in strand:
        prev=node("s",i)
        for x in variables:
            connect(prev,node("in",x,i));prev=node("out",x,i)
        ends[i]=prev
    connect(ends[1],ends[2])
    prev=ends[3]
    for n,C in enumerate(clauses):
        u,v=node("e",n),node("f",n)
        connect(prev,u)
        for j in range(3):connect(u,hubs[n,j]);connect(hubs[n,j],v)
        prev=v
    connect(prev,"t")
    return dict(adj),joins,words,hubs

pairs=(("s:1","s:2"),("s:3","t"))

def witness(clauses,words,hubs,true):
    arms=[]
    for i in (1,2,3):
        q=[node("s",i)]
        for x,w in words.items():
            q+=[node("in",x,i)]
            q+=[node("r",-x if x in true else x,i,p) for p in range(len(w))]
            q+=[node("out",x,i)]
        arms.append(q)
    for n,C in enumerate(clauses):
        j=next(j for j,l in enumerate(C) if l in true)
        arms[2]+=[node("e",n),hubs[n,j],node("f",n)]
    arms[2]+=["t"]
    return [arms[0]+arms[1][::-1],arms[2]]

def verify(adj,joins,paths):
    used=set();probes=0
    for (s,t),path in zip(pairs,paths,strict=True):
        pp=[path[0]]
        for a,b in zip(path,path[1:]):pp.extend(joins[a,b][1:])
        assert pp[0]==s and pp[-1]==t
        current=set(pp)
        assert len(current)==len(pp) and not used & current
        for j,x in enumerate(pp):
            assert not used & adj[x]
            assert (adj[x]&current)==set(pp[max(0,j-1):j]+pp[j+1:j+2])
            probes+=len(adj[x])
        used.update(pp)
    return probes

def load_z3():
    """Call the C solver API directly; no pip dependencies."""
    lib=CDLL(find_library("z3") or "libz3.so.4")
    for name,ret,args in [
       ("Z3_mk_config",c_void_p,[]), ("Z3_del_config",None,[c_void_p]),
       ("Z3_mk_context_rc",c_void_p,[c_void_p]), ("Z3_del_context",None,[c_void_p]),
       ("Z3_eval_smtlib2_string",c_char_p,[c_void_p,c_char_p])]:
        op=getattr(lib,name);op.argtypes=args;op.restype=ret
    return lib

def solve(adj,lib):
    # Deliberately ignorant of all rails and gates: test on the expanded graph.
    # Each color has its two terminals of degree one, its other used vertices
    # of degree two, and no adjacent vertex of the other color. Detached cycles
    # can be deleted, so this tests the actual induced-disjoint-path predicate.
    terms={u:color for color,pair in enumerate(pairs) for u in pair}
    ids={v:i for i,v in enumerate(adj)}
    data=["(set-logic QF_UF)"]
    for i in range(2*len(adj)): data.append(f"(declare-const x{i} Bool)")
    def atom(v,c):return 2*ids[v]+c
    def neg(x): return ~x
    def clause(*ss):
        data.append("(assert (or "+" ".join(f"x{v}" if v>=0 else f"(not x{~v})" for v in ss)+"))")
    for v in adj:
        if v in terms:clause(atom(v,terms[v]))
        clause(neg(atom(v,0)),neg(atom(v,1)))
        for c in (0,1):
            a=neg(atom(v,c)); N=[atom(u,c) for u in sorted(adj[v])]
            for u in adj[v]:
                if ids[v]<ids[u]:clause(a,neg(atom(u,1-c)))
            d=1 if v in terms else 2
            if len(N)<d: clause(a);continue
            for sub in combinations(N,len(N)-d+1):clause(a,*sub)
            for sub in combinations(N,d+1):clause(a,*map(neg,sub))
    data.append("(check-sat)")
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context_rc(cfg);lib.Z3_del_config(cfg)
    try: res=lib.Z3_eval_smtlib2_string(ctx,"\n".join(data).encode()).decode().strip()
    finally:lib.Z3_del_context(ctx)
    assert res in ("sat","unsat"),res
    return res=="sat"

def cases():
    for n in (1,2):
        L=tuple(j for i in range(1,n+1) for j in [i,-i])
        triples=list(combinations_with_replacement(L,3))
        for m in (1,2):
            for F in combinations_with_replacement(triples,m):
                if {abs(l) for C in F for l in C}==set(range(1,n+1)): yield F
    for n in (3,4):
        core=tuple(product(*[(i,-i) for i in range(1,4)]))
        if n==4:core=tuple((v[0],v[1],v[2]) for v in core)+((4,4,4),(-4,-4,-4))
        yield core
        for i in range(len(core)): yield core[:i]+core[i+1:]
    yield ((1,1,1),(-1,-1,-1),(-2,-2,-2))
    yield ((1,2,3),(-1,-2,3),(-3,2,1),(-2,-3,-1))
    yield ((2,2,2),(1,-1,-2),(-2,-2,-2),(1,1,-2))

def main():
    lib=load_z3()
    results=defaultdict(int)
    for F in cases():
        g,joins,words,hubs=build(F)
        assert max(map(len,g.values()))==5 and all(len(g[x])==1 for p in pairs for x in p)
        n,m=len(words),len(F)
        assert len(g)==321*n+386*m+10
        assert sum(map(len,g.values()))//2==359*n+433*m+8
        results["graphs"]+=1
        results["vertices"]+=len(g);results["edges"]+=sum(map(len,g.values()))//2
        results["three_edge_checks"]+=no_H3(g)
        good=list(truth(F))
        for a in good:
            results["witnesses"]+=1
            results["incidences"]+=verify(g,joins,witness(F,words,hubs,a))
        yes=solve(g,lib)
        assert yes==bool(good),F
        results["SAT" if yes else "UNSAT"]+=1
    print(dumps({"folded":results,"naive_failure":two_strand_failure()},sort_keys=True,indent=2))

if __name__=="__main__":main()
