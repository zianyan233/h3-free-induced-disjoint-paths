#!/usr/bin/env python3
"""Independent finite-state verification, including unbounded section lengths.

Use all physical port patterns from local degree and color constraints.
In particular neither a partial route direction nor one strand per rail
is assumed. A reachability fixed point represents arbitrarily many hubs.
"""
import json
from collections import defaultdict
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

IDLE, RED, BLUE = C = (0, 1, 2)
LIVE = (RED, RED, BLUE)
ZERO = (IDLE,) * 3
ACTIVE = LIVE + ZERO
INACTIVE = ZERO + LIVE
CUTS = tuple(product(C, repeat=6))


def compatible(color, neighbors):
    # Adjacency to an idle vertex causes no restriction. A used vertex
    # sees exactly two used neighbors, each of its own color.
    return color == IDLE or (
        neighbors.count(color) == 2 and all(x in (IDLE, color) for x in neighbors)
    )


def wires(color, neighbors, degree):
    # Any active thread forces its endpoint to have that same color.
    for p in product(C, repeat=degree):
        if all(x in (IDLE, color) for x in p) and compatible(color, neighbors+p):
            yield p


@lru_cache(None)
def star(width):
    patterns = set()
    for center in C:
        for leaves in product(C, repeat=width):
            choices = [wires(center, leaves, 2)] + [
                wires(leaf, (center,), 2) for leaf in leaves
            ]
            for ports in product(*choices):
                left, right = zip(*ports)
                patterns.add((left, right, center, leaves))
    return patterns


def graph(kind):
    # Signal order is S1,S2,S3,O1,O2,O3; H uses two extra clause wires.
    result = defaultdict(set)
    hub = kind == 'H'
    touched = (0,1,2) if hub else (0,3,5) if kind == '*' else (kind-1,3,4,5)
    free = [i for i in range(6) if i not in touched]
    for left,right,center,leaves in star(len(touched)-int(not hub)):
        flag = 0
        if hub:
            a,b = left[0],right[0]
            if left[0] != right[0]:
                flag = 4  # one clause port active, or a color change
            elif center and not a:
                flag = 8  # two active spokes within the rails
            elif center:
                flag = a  # through-red or through-blue
                assert a == b and leaves == ZERO
            else:
                assert a == b == 0
            left,right = left[1:],right[1:]
        for p in product(C,repeat=len(free)):
            u,v = [0]*6,[0]*6
            for i,x,y in zip(touched,left,right,strict=True):
                u[i],v[i] = x,y
            for i,x in zip(free,p,strict=True):
                u[i] = v[i] = x
            result[tuple(u)].add((tuple(v),flag))
    return result


STEPS = {k:graph(k) for k in (1,2,3,'*','H')}
U = (3,1,3,2)


@lru_cache(None)
def walk(x,word):
    points = {(x,0)}
    for k in word:
        points = {(z,uv|vw) for y,uv in points for z,vw in STEPS[k].get(y,())}
    return points


@lru_cache(None)
def run(x):
    # Least fixed point of U (H U)*. Flags accumulate by bitwise OR;
    # an invalid transfer cannot disappear by a compensating transfer.
    states = set(walk(x,U))
    todo = list(states)
    while todo:
        y,mask = todo.pop()
        for z,flag in walk(y,('H',)+U):
            hit = (z,mask|flag)
            if hit not in states:
                states.add(hit)
                todo.append(hit)
    return states


TRIPLES = {p for c in C for p in wires(c,(),3)}


def enter(x):
    return all((c,x[i],x[i+3]) in TRIPLES for i,c in enumerate(LIVE))


def exit_signals(x):
    return product(*[[c for c in C if (x[i],x[i+3],c) in TRIPLES] for i in range(3)])


def ready(x):
    return x[0] == RED and x[2] == BLUE and x.count(RED) == 2 and x.count(BLUE) == 1


def variable(last):
    answers = set()
    for start in filter(enter,CUTS):
        for plus,mask in run(start):
            for mid,_ in walk(plus,(3,1)):
                renamed = mid[3:]+mid[:3]
                for minus,other in run(renamed):
                    for end,_ in walk(minus,(3,last)):
                        for out in exit_signals(end):
                            answers.add((start,mask,other,end,out))
    return answers


def check():
    assert len(TRIPLES) == 7 and sum(map(enter,CUTS)) == 8
    # Independent checks of the four-gate synchronizer.
    blocked = 0
    for x in CUTS:
        if RED in x[3:] and BLUE in x[3:]:
            blocked += 1
            expect = {(x,0)} if x[:3] == ZERO else set()
            assert walk(x,U) == expect
        if enter(x):
            assert all(y==INACTIVE or ready(y) for y,_ in walk(x,U))
    with_hubs = run(ACTIVE)
    assert with_hubs and all(ready(y) and mask==0 for y,mask in with_hubs)
    assert run(INACTIVE) == {(INACTIVE,k) for k in range(4)}
    accepted = variable('*')
    starts = {x for x,_,_,_,_ in accepted}
    assert starts == {ACTIVE,INACTIVE,(1,1,0,0,0,2)}
    for x,p,m,e,out in accepted:
        assert out == LIVE
        assert p == 0 and m < 4 if x[0] == RED else m == 0 and p < 4
        assert all((e[i],e[i+3]) in ((c,0),(0,c)) for i,c in enumerate(LIVE))
    # This control only concerns the local implication, not a global
    # negative instance. An uncapped last gate does not force handoff.
    bad = {out for _,_,_,_,out in variable(1) if out != LIVE}
    assert (0,0,BLUE) in bad
    return {
        "physical_star_patterns": {str(d):len(star(d)) for d in (2,3)},
        "cut_states":len(CUTS), "entry_choices":sum(map(enter,CUTS)),
        "mixed_O_states":blocked, "accepted_initial_vectors": sorted(starts),
        "all_finite_hub_counts_signatures":len(accepted),
        "accepting_output_vectors":sorted({z[-1] for z in accepted}),
        "uncapped_wrong_local_outputs":sorted(bad),
    }


if __name__ == "__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
