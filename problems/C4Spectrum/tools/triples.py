"""Optimal C4-saturated hub splits in the range r(r+5)//6 <= q.

The construction uses a packing of triangles outside a hole. Every
triangle saves two pole labels at the cost of one edge of the split.
"""
import argparse
from itertools import combinations
from poles import decompose, highest
from spectrum import check
from split import open_plane, layer


def threshold(r):
    return r*(r+5)//6


def optimum(q, r):
    return min(r*r//2, (r*r+r+2*q)//4)


def pack(points, k):
    """Pack all allowable pairs except the pairs left as single blocks.

    The first k points are the leaves. Split off the last ceil(n/2)
    points or all the non-leaves, whichever block is smaller.
    """
    n = len(points)
    if n == k:
        return []
    b = max(k, n//2)
    big, small = points[:b], points[b:]
    l = len(small)
    fam = []
    for i,j in combinations(range(l),2):
        a = (i+j) % l
        if a < b:
            fam.append(tuple(sorted((small[i],small[j],big[a]))))
    fam.extend(pack(big,k))
    return fam


def plan(q, h, gain):
    r = h+1
    if (q >= 4 and 0 <= h <= q and (3*h+1)//2 <= gain <= 2*h
            and (gain < 2*h or h == 0 or q < threshold(r))):
        return dict(family="fringe",q=q,h=h,n=q*q+q+r,m=highest(q)+gain,
                    singles=2*gain-3*h,matched=2*h-gain)
    if not (q >= 4 and h >= 1 and q >= threshold(r) and 2*h <= gain <= optimum(q,r)):
        raise ValueError("require q>=4, h>=0, q>=(h+1)*(h+6)//6 and ceil(3h/2)<=gain<=optimum")
    def score(k):
        p = r*(r-1)//2 - k*(k-1)//2
        f = k + (h-k)//2
        return min(p, (p+q)//2)+f
    lo, hi = (1 if r%2==0 else 2), h
    while lo < hi:
        k = (lo+hi+1)//2
        if score(k) >= gain:
            lo = k
        else:
            hi = k-1
    k = lo
    d = layer(k,h-k)-gain
    p = r*(r-1)//2 - k*(k-1)//2
    if d < k and p-d <= q:
        cut, t = d, 0
    else:
        cut, t = 0, d
    check(0 <= cut < k and (cut==0 or k<h), "cut size")
    check(0 <= t and p-cut-2*t <= q, "pole capacity")
    return dict(family="triples",q=q,h=h,n=q*q+q+r,m=highest(q)+gain,k=k,
                omitted=cut,triangles=t,poles=p-cut-2*t)


def blocks(w):
    q,h,k = w["q"],w["h"],w["k"]
    r,cut,t = h+1,w["omitted"],w["triangles"]
    pairs = {(i,j) for i,j in combinations(range(r),2) if not (i>=1 and j<=k)
             and not (1<=i<=cut and j==k+1)}
    l = list(range(1,k+1)) + [0] + list(range(k+1,r))
    fam = pack(l,k) if t else []
    check(len(fam)>=t,"triangle packing")
    out = fam[:t]
    for tri in out:
        for edge in combinations(tri,2):
            pairs.remove(edge)
    out.extend(sorted(pairs))
    check(len(out)==w["poles"],"pole count")
    return out+[(0,)]*(q-len(out))


def make(w):
    if w["family"]=="fringe":
        q,h,d,t = w["q"],w["h"],w["singles"],w["matched"]
        g = open_plane(q)
        c = g.new(range(q*q,q*q+q))
        for i in range(d):
            g.new([c,q*q+i])
        for _ in range(t):
            u = g.new([c])
            g.new([c,u])
        check(d+2*t==h and len(g.adj)==w["n"] and g.size==w["m"],w)
        return g,None
    q,h,k = w["q"],w["h"],w["k"]
    g = open_plane(q)
    x = [g.new([]) for _ in range(h+1)]
    for i in range(1,k+1):
        g.edge(x[0], x[i])
    for i in range((h-k)//2):
        g.edge(x[k+1+i],x[h-i])
    for a,slot in enumerate(blocks(w)):
        for i in slot:
            g.edge(q*q+a,x[i])
    check(len(g.adj)==w["n"] and g.size==w["m"],w)
    return g,None


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("gain", type=int)
    parser.add_argument("--compact", action="store_true")
    args = parser.parse_args()
    try:
        decompose(args.q)
        if args.q<4 or (args.q>128 and not args.compact):
            raise ValueError("require q>=4, use --compact for q>128")
        w = plan(args.q,args.h,args.gain)
    except ValueError as exc:
        parser.error(str(exc))
    print(w)
    if not args.compact:
        g,root = make(w)
        g.audit(root=root)
        print(f"PASS. Order {len(g.adj)} size {g.size} with all pairs checked.")
