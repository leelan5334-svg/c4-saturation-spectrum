"""Dense C4-saturated graphs on q^2+q+1+h vertices, 1 <= h <= q.

The signed excess r is measured from E+2h, E=q(q+1)^2/2.
The code constructs actual adjacency sets and is intended for modest q.
The proof for arbitrary prime powers q >= 64 is in 加点与递归.md.
"""
import argparse
from poles import construct, decompose, highest, intervals, split, tables
from spectrum import Graph, check, low_graph
from gaps import complete


def cut(g, a, b):
    g.adj[a].remove(b)
    g.adj[b].remove(a)


def over_hub(g, q, columns):
    for j in columns:
        g.new([q*q+q, q*q+j])


def across_columns(q, h, k):
    """Break k matching edges between columns 0 and 1."""
    check(1 <= k <= q and 1 <= h <= q, ("across", q,h,k))
    g = construct(q)
    neg = tables(q)[1][0]
    for u in range(k):
        cut(g, u, q+neg[u])
        if u:
            cut(g, q*q, u)
    g.new([q*q+1, *range(k)])
    over_hub(g, q, range(1,h))
    return g


def caps_at_zero(g, q, h, pairs=0):
    """Attach h-2*pairs caps at old edges of (0,0), and pairs triangles."""
    # Old neighbours of the root still have large degree. The existing
    # padding triangles contribute only degree-two neighbours.
    old = sorted(v for v in g.adj[0] if len(g.adj[v]) > 2)
    check(len(old) == q and 0 <= 2*pairs <= h <= q, ("caps", q,h,pairs,len(old)))
    for v in old[:h-2*pairs]:
        check(not (g.adj[v] & g.adj[0]), ("triangulated root edge",v))
        g.new([0,v])
    g.pad(pairs)
    return g


def windows(q, h):
    """Return inclusive deficit windows with parameters for the old graphs."""
    yield 0,0,"base",()
    yield 1,q,"two columns",()
    for lo,hi,t,k,a,b in intervals(q):
        if k or a:
            yield lo,hi,"deleted columns",(t,k,a,b,0)
        elif h <= q-18:
            yield lo,hi,"hub",(t,0,a,b,0)
        else:
            for pairs in range(min(4,h//2)+1):
                yield lo+t+pairs,hi+pairs,"root",(t,0,1,b,pairs)


def negative(q,h,d):
    for lo,hi,method,params in windows(q,h):
        if not lo <= d <= hi:
            continue
        if method == "base":
            return method, caps_at_zero(construct(q),q,h)
        if method == "two columns":
            return method, across_columns(q,h,d)
        t,k,a,b,pairs = params
        sizes = split(t*a+d-lo,t,a,b)
        g = construct(q,sizes,k)
        if method == "hub":
            over_hub(g,q,[0,*range(3*t+1,q)][:h])
        else:
            caps_at_zero(g,q,h,pairs)
        return f"{method}, sizes={sizes}, removed={k}, triangles={pairs}",g
    raise ValueError("outside the supplied deficit windows")


def matching(q):
    """A full induced matching of q untriangulated edges, plus its pole."""
    mul,sub = tables(q)
    F = range(q)
    if q % 2:
        # u = a^2/2, computed in the field (including extension fields).
        half = {sub[u][sub[0][u]]:u for u in F}
        return q*q+q, [(q*q+a,a*q+half[mul[a][a]]) for a in F]
    # In characteristic 2 use only columns 1 and b. Translation by b
    # preserves the chosen column, while 1 and b^2 interchange the two.
    b = 2   # field element with coefficient vector (0,1,0,...)
    c = sub[1][mul[b][b]]
    shifts = (0,b,c,sub[b][c])
    def first(u):
        return min(sub[u][r] for r in shifts)
    def col(u):
        return 1 if first(u) < first(sub[u][1]) else b
    return q*q, [(u,col(u)*q+u) for u in F]


def paste(g, arms, f):
    old = len(g.adj)
    check(len(arms) == len(f.adj), "arm count")
    for x,y in arms:
        g.new([x,y])
    for i, row in enumerate(f.adj):
        for j in row:
            if i < j:
                g.edge(old+i,old+j)


def lift(q,h,f):
    """Attach a C4-saturated labelled graph f, filling unused arms at the pole."""
    t = len(f.adj)
    check(0 <= t <= h <= q, ("lift",q,h,t))
    f.audit(root=None)
    g = construct(q)
    z, arms = matching(q)
    paste(g,arms[:t],f)
    for y,_ in arms[t:h]:
        g.new([z,y])
    return g


def adjusted(q, h, f, s):
    """Insert f unchanged and save s edges from its two-edge attachments."""
    t = len(f.adj)
    check(0 <= s <= t <= h <= q, ("adjust",q,h,t,s))
    if s == 0:
        return lift(q,h,f)
    g = construct(q)
    mul,sub = tables(q)
    f.audit(root=None)
    pos = range(t)
    # The first s indices are the modified ones, after an optional relabelling.
    # A label carrying column 0 must be nonadjacent to all modified labels.
    if q%2:
        idx = list(pos)
        if t == q:
            j = min(pos,key=lambda i:len(f.adj[i]))
            spare = [i for i in pos if i != j and j not in f.adj[i]]
            check(len(spare) >= s,("not enough nonneighbours",q,s))
            idx = spare[:s]+[i for i in pos if i != j and i not in spare[:s]]+[j]
        cols = [*range(1,q),0]
        z,normal = matching(q)
        bad = {sub[0][normal[b][1]%q] for b in range(q)}
        arms = [None]*t
        for i,j in enumerate(idx):
            b = cols[i]
            if i >= s:
                arms[j] = normal[b]
                continue
            u = next(u for u in range(q) if u not in bad and u != normal[b][1]%q)
            bad.update((u,sub[0][u]))
            cut(g,u,b*q+sub[0][u])
            arms[j] = (q*q+b,u)
        paste(g,arms,f)
        over_hub(g,q,cols[t:h])
    else:
        # All ordinary attachments use columns 1 and 2. Reserve disjoint
        # nonzero columns for the modified ones.
        check(s <= q-3, ("nonzero columns",q,s))
        _,arms = matching(q)
        for i in range(s):
            b = i+3
            cut(g,i,b*q+i)
            arms[i] = (q*q+b,i)
        paste(g,arms[:t],f)
        for u in range(t,h):
            g.new([q*q,u])
    check(g.size == highest(q)+2*h+f.size-s, ("adjusted count",q,h,t,s))
    return g


def fan(t):
    """A universal vertex and a maximum matching on the other vertices."""
    f = Graph(1)
    f.pad((t-1)//2)
    if t%2 == 0:
        f.new([0])
    return f


def descend(f,target):
    """Select a saturated graph with size in [target, target+sqrt(t)].

    Delete a minimum-degree vertex and complete greedily. The order drops
    each time, even if that step increases the edge count.
    """
    if not 0 <= target <= f.size:
        raise ValueError("the seed must have at least the target size")
    f = complete(f)
    while f.size > target:
        t = len(f.adj)
        v = min(range(t),key=lambda i:len(f.adj[i]))
        trial = Graph(t-1)
        new = {a:i for i,a in enumerate(j for j in range(t) if j != v)}
        for i,row in enumerate(f.adj):
            for j in row:
                if j < i and v not in (i,j):
                    trial.edge(new[i],new[j])
        if trial.size < target:
            check((f.size-target)**2 <= t, "gap bound")
            break
        f = complete(trial)
    return f


def from_seed(q,h,seed,target):
    """Use any given C4-free seed on h vertices, without having to know ex(h)."""
    check(len(seed.adj) == h and 0 <= target <= seed.size, "seed range")
    f = descend(seed,target)
    g = adjusted(q,h,f,f.size-target)
    check(g.size == highest(q)+2*h+target and len(g.adj) == q*q+q+1+h, "seed output")
    return g


def build(q,h,r):
    """Return a graph with E+2h+r edges, or raise outside implemented ranges."""
    if q < 7 or not 1 <= h <= q:
        raise ValueError("requires a prime power q >= 7 and 1 <= h <= q")
    decompose(q)
    if r <= 0:
        method, g = negative(q,h,-r)
    elif r <= 3*(h-1)//2:
        t = next(i for i in range(1,h+1) if 3*(i-1)//2 >= r)
        f = fan(t)
        method = "windmill" if f.size == r else "adjusted windmill"
        g = adjusted(q,h,f,f.size-r)
    elif h >= 5 and r <= 2*h-5:
        method, g = "interval lift",lift(q,h,low_graph(h,r))
    else:
        raise ValueError("outside implemented ranges, no assertion of nonexistence")
    check(len(g.adj) == q*q+q+1+h and g.size == highest(q)+2*h+r,
          ("counts",q,h,r,method,g.size))
    return method,g


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q",type=int)
    ap.add_argument("h",type=int)
    ap.add_argument("excess",type=int,help="signed excess over q(q+1)^2/2 + 2h")
    args = ap.parse_args()
    if args.q > 128:
        ap.error("the explicit demonstration is intended for q <= 128")
    try:
        method, g = build(args.q,args.h,args.excess)
    except ValueError as exc:
        ap.error(str(exc))
    g.audit(root=None)
    print("Construction:",method)
    print("PASS. Order",len(g.adj),"size",g.size,"with all pairs checked.")
