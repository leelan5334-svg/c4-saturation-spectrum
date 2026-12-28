"""Check graph witnesses, zero-gap interval arithmetic, and the recursive lift."""
import argparse
from pathlib import Path
from extend import adjusted, build, construct, descend, fan, from_seed, highest, lift, matching, windows
from spectrum import Graph, check

report = []


def say(s):
    print(s, flush=True)
    report.append(s)


def test_windows():
    n = 0
    for q in (64,67,71,73,79,81,97,101,121,125,128):
        for h in range(1,q+1):
            end = -1
            for lo,hi,method,params in windows(q,h):
                check(lo <= end+1 and lo <= hi, ("gap",q,h,lo,hi,end,method,params))
                if params:
                    t,k,a,b,pairs = params
                    check(hi-lo == t*(b-a) and 2*pairs <= h, ("width",q,h,params))
                end = max(end,hi)
            check(end >= q**3//200, ("short",q,h,end))
            n += 1
    say(f"All {n} (q,h) windows for 11 prime powers q=64,...,128 have no deficit gap through floor(q^3/200).")


def test_matching():
    count = 0
    for q in (7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,67,81,125,128):
        g = construct(q)
        z,arms = matching(q)
        used = {v for e in arms for v in e}
        check(len(used) == 2*q and z not in used, ("disjoint",q))
        for y,x in arms:
            check(g.adj[x] & used == {y} and g.adj[y] & used == {x}, ("induced",q,x,y))
            check(not g.adj[x] & g.adj[y] and not g.adj[y] & g.adj[z],
                  ("common neighbour",q,x,y))
            check(y in g.adj[z], ("pole edge",q,y))
            count += 1
    say(f"Verified {count} matching edges, their common pole and all cross-nonadjacencies for 20 fields.")


def test_ranges():
    n = 0
    for q in (7,8,9,11,13,16,17):
        for h in range(1,q+1):
            for r in range(-q,max(2*h-5,3*(h-1)//2)+1):
                _,g = build(q,h,r)
                g.audit(root=None)
                n += 1
    say(f"All {n} graphs for seven smaller fields passed. All h and all signed excesses -q through max(2h-5,floor(3(h-1)/2)) tested.")


def test_lift():
    # Enumerate labelled graphs, independent of the windmill and low-interval code.
    count = attempts = 0
    for t in range(1,7):
        potential = [(i,j) for i in range(t) for j in range(i)]
        for mask in range(1<<len(potential)):
            attempts += 1
            f = Graph(t)
            for k,(i,j) in enumerate(potential):
                if mask>>k & 1:
                    f.edge(i,j)
            if any(len(f.adj[i] & f.adj[j]) > 1 for i,j in potential):
                continue
            if any(j not in f.adj[i] and not any(
                b in f.adj[a] for a in f.adj[i] for b in f.adj[j]) for i,j in potential):
                continue
            for q,h in ((7,t),(8,8)):
                g = lift(q,h,f)
                check(g.size == highest(q)+2*h+f.size and len(g.adj) == q*q+q+1+h,
                      ("recursion",q,t,h,mask))
                g.audit(root=None)
                count += 1
    say(f"Screened all {attempts} labelled graphs of orders 1 to 6 and checked {count} lifts of saturated graphs in two characteristics.")


def test_adjustments():
    count = 0
    for q in (64,67):
        for t in (1,2,7,q-1,q):
            for s in sorted({1, min(t,2), min(t,4), min(t,8)}):
                f = fan(t)
                g = adjusted(q,q,f,s)
                check(len(g.adj) == q*q+q+1+q and g.size == highest(q)+2*q+f.size-s,
                      ("adjust",q,t,s))
                g.audit(root=None)
                count += 1
    say(f"All {count} adjusted lifts passed, including eight edge deletions, t=q and a universal vertex.")
    count = 0
    seed = construct(3)
    for q in (16,17):
        for r in range(seed.size+1):
            f = descend(seed,r)
            check(r <= f.size and (f.size-r)**2 <= len(f.adj),("deletion",q,r))
            g = from_seed(q,len(seed.adj),seed,r)
            g.audit(root=None)
            count += 1
    say(f"All {count} targets from two 13-vertex, 24-edge seeds passed, including the full endpoint.")
    # Use a much larger saturated seed with 57 vertices and 224 edges.
    seed = construct(7)
    for q in (64,67):
        for r in (0,1,2,78,83,123,199,216,217,218,219,220,221,222,223,224):
            g = from_seed(q,len(seed.adj),seed,r)
            g.audit(root=None)
    say("Verified 32 selected targets from the 57-vertex polarity graph, including every excess 216 through 224.")


def test_large():
    count = 0
    methods = set()
    for q in (64,67):
        vals = [(1,-1),(1,-q),(2,1),(3,2),(4,2),(q-18,-(2*q-2)),
                (q-17,-(2*q-1)),(q,-2*q+2),(q,-3*q+1),(q,-3*q+2),
                (q,-3*q+3),(q,-4*q),(q,-6*q),(q,-q),(q,-1),(q,0),
                (q,2),(q,5),(q,3*(q-1)//2),(q,2*q-5),
                (1,-(q**3//200)),(q,-(q**3//200))]
        for h,r in vals:
            method,g = build(q,h,r)
            g.audit(root=None)
            methods.add(method.split(",")[0])
            count += 1
        say(f"q={q}: {len(vals)} endpoint, overlap, rounding and exceptional cases passed.")
    check(len(methods) == 8,methods)
    say(f"All {count} large witnesses passed. Families: {', '.join(sorted(methods))}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    test_windows()
    test_matching()
    test_ranges()
    test_lift()
    test_large()
    test_adjustments()
    say("PASS. Every constructed graph above was tested for all unordered pairs. The finite checks supplement the proof.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification/extend.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
