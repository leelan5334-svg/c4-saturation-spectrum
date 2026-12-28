"""Construct a C4-saturated graph with prescribed order n and size m.

The finite theorem starts at 3393 vertices. Smaller orders are supported
in the low range. By default only a compact description is printed for
orders above 6000. No third-party package is needed.
"""
import argparse
import json
from functools import lru_cache
from math import isqrt
from extend import across_columns, fan, from_seed, over_hub
from poles import construct, decompose, highest
from split import pairs_spec, pencil_spec, make as split_graph
from triples import plan as triple_spec, make as triple_graph
from spectrum import Graph, check, low_spec, low_graph, minimum, next_prime
from window_math import Rectangle, peak, foot, start, entry

PREVIOUS = (64,83,109,139,181,241,317,421,557,739,983,1307,1741,2311,3079,
            4099,5449,7253,9661,12853,17137,22817,30403,40531,54037)


@lru_cache(None)
def power_at_most(x):
    while x >= 2:
        try:
            decompose(x)
            return x
        except ValueError:
            x -= 1
    return 0


def previous(q):
    """The verified table, then the elementary-window version via Nagura."""
    if q <= 64:
        raise ValueError("no predecessor required")
    p = max(p for p in PREVIOUS if p < q) if q < 65537 else next_prime((3*q+3)//4)
    check(64 <= p < q and 3*q <= 4*p,("predecessor",p,q))
    return p


def bound(n):
    q = power_at_most(isqrt(n))
    return (3*(n-1)+q**3-3*q*q-2*q+4)//2


def bases():
    yield 16,16,2,7
    yield 17,16,2,8
    yield 17,17,3,8
    yield 19,17,2,9
    yield 19,18,3,9
    yield 19,19,3,9
    yield 23,18,2,11
    yield 23,19,3,11
    for q in (23,27,31,37,47,53):
        for s in range(start(q),q+1):
            yield q,s,3,(q-1)//2


def frame_spec(n,m,q):
    target = 2*m-3*(n-1)
    if target <= peak(53,53):
        for a,s,b,t in bases():
            if foot(a,s,b,t) <= target <= peak(a,s):
                return Rectangle(a,s,b,t).pick(n,m)
        return None
    while q > 64 and target < entry(q):
        q = previous(q)
    if not entry(q) <= target <= peak(q,q):
        return None
    l,r = start(q),q
    while l < r:
        s = (l+r)//2
        if peak(q,s) >= target:
            r = s
        else:
            l = s+1
    return Rectangle(q,l,3,(q-1)//2).pick(n,m)


def seed_spec(h):
    """A concrete free graph on h vertices. Isolated vertices may be added."""
    seeds = [(3*(h-1)//2,"fan",0)]
    if h >= 5:
        seeds.append((2*h-5,"low",0))
    p = power_at_most((isqrt(4*h-3)-1)//2)
    if p >= 3:
        seeds.append((highest(p),"plane",p))
    return max(seeds)


def plan(n,m):
    if n < 5 or m < minimum(n):
        raise ValueError("require n >= 5 and m >= floor((3n-5)/2)")
    if m <= 2*n-5:
        return low_spec(n,m)
    if n < 3393:
        raise ValueError("the general high-density range starts at n = 3393")
    q = power_at_most(isqrt(n))
    h = n-(q*q+q+1)
    r = m-highest(q)-2*h
    if h == 0 and r in (0,1-q,2-q):
        return dict(family="plane" if r == 0 else "restore",n=n,m=m,q=q,deficit=-r)
    if 1 <= h <= q:
        if -q <= r <= 0:
            return dict(family="transfer",n=n,m=m,q=q,h=h,k=-r)
        if r > 0 and q >= 64:
            size,kind,p = seed_spec(h)
            if r <= size:
                return dict(family="seed",n=n,m=m,q=q,h=h,excess=r,
                            seed=kind,seed_q=p,seed_edges=size)
    w = frame_spec(n,m,q)
    if w is not None:
        return w
    # The largest complete projective order can use a different field
    # than the largest square below n. Try the split families at that order.
    p = power_at_most((isqrt(4*n-3)-1)//2)
    h = n-(p*p+p+1)
    gain = m-highest(p)
    if 1 <= h <= p and 2*h <= gain <= (h+1)**2//2:
        try:
            return pairs_spec(p,h,gain)
        except ValueError:
            pass
        try:
            return triple_spec(p,h,gain)
        except ValueError:
            pass
    if p >= 25 and h >= 8 and gain >= 3*h//2:
        a = power_at_most(min(isqrt(p),h-3))
        while a >= 5:
            try:
                return pencil_spec(p,h,gain,a)
            except ValueError:
                a = power_at_most(a-1)
    raise ValueError("outside implemented ranges, no assertion of nonexistence")


def induced(g,ids):
    relabel = {v:i for i,v in enumerate(ids)}
    check(len(relabel) == len(ids),"repeated vertex")
    f = Graph(len(ids))
    for x,i in relabel.items():
        for y in g.adj[x]:
            if y in relabel and i < relabel[y]:
                f.edge(i,relabel[y])
    return f


def seed_graph(spec):
    h = spec["h"]
    if spec["seed"] == "plane":
        g = construct(spec["seed_q"])
        g.adj.extend(set() for _ in range(h-len(g.adj)))
    elif spec["seed"] == "low":
        g = low_graph(h,2*h-5)
    else:
        g = fan(h)
    check(len(g.adj) == h and g.size == spec["seed_edges"],"seed mismatch")
    return g


def materialize(w):
    """Build an actual labelled graph. Returns (graph, root or None)."""
    family,n,m = w["family"],w["n"],w["m"]
    q,root = w.get("q"),0
    if family in ("odd_matching","triangle_with_leaves"):
        g = low_graph(n,m)
    elif family == "plane":
        g = construct(q)
    elif family == "restore":
        # Remove an absolute point or an ordinary point, cap zP_0.
        x = 0 if w["deficit"] == q-2 else q
        z = q*q+q
        ids = [z,q*q]+[v for v in range(z) if v not in (x,q*q)]
        g = induced(construct(q),ids)
        g.new([0,1])
    elif family == "transfer":
        if w["k"]:
            g = across_columns(q,w["h"],w["k"])
        else:
            g = construct(q)
            over_hub(g,q,range(w["h"]))
        root = None
    elif family == "seed":
        g = from_seed(q,w["h"],seed_graph(w),w["excess"])
        root = None
    elif family in ("pairs","pencil"):
        g,root = split_graph(w)
    elif family == "triples":
        g,root = triple_graph(w)
    elif family == "frame":
        s = w["s"]
        f = Rectangle(q,s,w["b"],w["t"])
        dead = set(f.deleted(w["deleted"]))
        z = q*q+q
        ids = [q*q+1,z,z+1]+[q*q+i for i in range(s) if i != 1]
        ids += [q*i+j for i in range(s) for j in range(q) if (i,j) not in dead]
        g = induced(across_columns(q,1,w["k"]),ids)
        if w["cap"]:
            g.new([0,1])
        g.pad(w["pad"])
    else:
        raise ValueError("unknown family")
    check(len(g.adj) == n and g.size == m,(w,len(g.adj),g.size))
    return g,root


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n",type=int)
    ap.add_argument("m",type=int)
    ap.add_argument("--compact",action="store_true",help="only determine the parameters")
    ap.add_argument("--check",action="store_true",help="check every pair, up to 17000 vertices")
    args = ap.parse_args()
    if args.check and (args.compact or args.n > 17000):
        ap.error("--check requires n <= 17000 and is incompatible with --compact")
    try:
        spec = plan(args.n,args.m)
    except ValueError as exc:
        ap.error(str(exc))
    print(json.dumps(spec,sort_keys=True))
    if args.check or not args.compact and args.n <= 6000:
        graph,root = materialize(spec)
        graph.audit(root=root)
        print("PASS. Order",len(graph.adj),"size",graph.size,"with all pairs checked.")
    else:
        print("Compact parameters only. No graph materialized.")
