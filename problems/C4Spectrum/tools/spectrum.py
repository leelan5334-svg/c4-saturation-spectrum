"""Construct rooted C4-saturated graphs and compact witnesses for the dense range.

No third-party dependency. Large witnesses are formulas, never adjacency matrices.
"""
from dataclasses import asdict, dataclass
from itertools import islice, product
from math import isqrt
import argparse
import json

P0 = 65537
# A shorter interval in the deletion construction makes contiguous columns
# effective all the way down to the threshold of the formal theorem.
FIRST = 40009
ACTIVE = tuple(range(2, 33, 2))


def check(condition, info):
    if not condition:
        raise AssertionError(info)


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def prev_prime(n):
    if n < 2:
        raise ValueError("no prime at most n")
    if n == 2:
        return 2
    n -= (n % 2 == 0)
    while not prime(n):
        n -= 2
    return n


def next_prime(n):
    n = max(n, 2)
    while not prime(n):
        n += 1
    return n


def iroot3(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def minimum(n):
    return (3*n-5)//2


class Graph:
    """Small explicit simple graph. Vertex 0 is the root."""
    def __init__(self, n):
        self.adj = [set() for _ in range(n)]

    def edge(self, a, b):
        check(a != b and b not in self.adj[a], ("loop/duplicate", a, b))
        self.adj[a].add(b)
        self.adj[b].add(a)

    def new(self, neighbors):
        v = len(self.adj)
        self.adj.append(set())
        for w in neighbors:
            self.edge(v, w)
        return v

    def pad(self, count):
        for _ in range(count):
            self.new([0, self.new([0])])

    @property
    def size(self):
        return sum(map(len, self.adj))//2

    def audit(self, saturated=True, root=0):
        """Check A^2 and A^3 by unions, without using the construction proof."""
        n = len(self.adj)
        universe = (1 << n) - 1
        rows = [sum(1 << v for v in nbrs) for nbrs in self.adj]
        two = []
        for v, nbrs in enumerate(self.adj):
            seen = 0
            for w in nbrs:
                check(v in self.adj[w] and v != w, ("not simple", v, w))
                row = rows[w] & ~(1 << v)
                check(not (row & seen), ("4-cycle from", v, w))
                seen |= row
            two.append(seen)
        if root is not None:
            check((two[root] | rows[root] | (1 << root)) == universe, "root distance exceeds 2")
        missing = []
        for v, nbrs in enumerate(self.adj):
            three = 0
            for w in nbrs:
                three |= two[w]
            absent = universe & ~(three | rows[v] | (1 << v))
            if absent:
                missing.extend((v, w) for w in range(v+1,n) if absent >> w & 1)
        if saturated:
            check(not missing, ("unsaturated pairs", missing[:10]))
        return missing


def skeleton(t, original=False):
    """0=y, 1=x, 2=z. The two rows have indices 0,...,t-1."""
    if t < 1 or not original and t % 2 == 0:
        raise ValueError("the construction uses an odd positive number of paths")
    g = Graph(2*t+3)
    g.edge(0, 1)
    g.edge(0, 2)
    a = lambda i: 3+i
    b = lambda i: 3+t+i
    for i in range(t):
        g.edge(1, a(i))
        g.edge(a(i), b(i))
        g.edge(b(i), 2)
    if original:
        # Only for testing the matching printed in the source paper.
        for i in range(0,t-1,2):
            g.edge(a(i), a(i+1))
        for i in range(1,t-1,2):
            g.edge(b(i), b(i+1))
    else:
        for i in range(t):
            if i < t-1-i:
                g.edge(a(i), a(t-1-i))
            if i < t-i < t:
                g.edge(b(i), b(t-i))
    return g


def low_spec(n, m):
    if n < 5 or not minimum(n) <= m <= 2*n-5:
        raise ValueError("outside the low-density interval")
    w = 2*m + 5 - 3*n
    if w < 0:
        return dict(family="triangle_with_leaves", pad=(n-6)//2, n=n, m=m)
    u, j = divmod(w, 4)
    pad = 2*n-5-m
    check(4*u+5+j+2*pad == n and 8*u+5+2*j+3*pad == m, (n,m))
    return dict(family="odd_matching", t=2*u+1, caps=j, pad=pad, n=n, m=m)


def low_graph(n, m):
    spec = low_spec(n, m)
    if spec["family"] == "triangle_with_leaves":
        g = Graph(6)
        for i in range(3):
            g.edge(i, (i+1) % 3)
            g.edge(i, i+3)
    else:
        t = spec["t"]
        g = skeleton(t)
        for x, y in [(1,3+t//2), (0,1), (0,2)][:spec["caps"]]:
            check(y in g.adj[x] and not g.adj[x].intersection(g.adj[y]), (x,y))
            g.new([x,y])
    g.pad(spec["pad"])
    check(len(g.adj) == n and g.size == m, spec)
    return g


def explicit_affine(p, s, deleted):
    """Materialize only small examples. Build the graph from the adjacency equation."""
    points = [v for v in product(range(s), range(p)) if v not in deleted]
    ids = {v: i+1 for i, v in enumerate(points)}
    g = Graph(len(points)+1)
    for (a,u), i in ids.items():
        if a == 0:
            g.edge(0,i)
        for b in range(s):
            j = ids.get((b, (a*b-u)%p))
            if j is not None and i < j:
                g.edge(i,j)
    return g


def F(p, s, k):
    return p*s*s - (3*p+1)*s + 2*p - (2*s-3)*k


def krange(n, p, s):
    first = p + (n-1-p*s+p) % 2
    last = 2*p + (n-1-p*s) % 2
    return first, last


def interval(n, p, s):
    first, last = krange(n, p, s)
    return F(p, s, last), F(p, s, first)+4*p


def removal_counts(p, k, e):
    r = p//(32 if p >= P0 else 28)
    u, v = divmod(e, 16)
    fill = k-16*r-16-u-v
    check(0 <= u <= 16*(r-1024) and 0 <= v < 16 and 0 <= fill <= 80*r, (p, k, e))
    return r, u, v, fill


def removed_points(p, k, e):
    """Deterministic lexicographic version of the four choices in Lemma 2."""
    r, u, v, fill = removal_counts(p, k, e)
    for a in ACTIVE:
        for w in range(2*r,3*r):
            yield a,w
    for w in range(5*r,5*r+16):
        yield 2,w
    yield from islice(((a, p-w) for a in ACTIVE for w in range(2*r,3*r-1024)), u)
    for w in range(5*r,5*r+v):
        yield 2,p+4-w
    yield from islice(((a, w) for a in ACTIVE for w in range(7*r,12*r)), fill)


@dataclass(frozen=True)
class Dense:
    n: int
    m: int
    p: int
    s: int
    k: int
    e: int
    pad: int

    def audit(self, check_prime=True):
        n, m, p, s, k, e, pad = self.n, self.m, self.p, self.s, self.k, self.e, self.pad
        check(not check_prime or prime(p), ("not prime", p))
        check(p >= FIRST and (p+39)//2 <= s <= p and n >= p*p, self)
        check(p <= k <= 2*p+1 and 0 <= e <= 2*p and pad >= 0, self)
        check(s-16 >= (p+7)//2 and p*s+1-k+2*pad == n, self)
        before = p*s*(s-1)//2 + s*((p-1)//2) + p
        check(before - s*k + e + 3*pad == m, self)
        removal_counts(p,k,e)

    def describe(self):
        r, u, v, fill = removal_counts(self.p, self.k, self.e)
        return dict(family="affine", **asdict(self), r=r, coarse=u, fine=v, fill=fill,
                    columns="0,...,s-1", removal="removed_points(p,k,e) in spectrum.py")


def dense_for_prime(n, m, p):
    q = 2*m-3*(n-1)
    lo, hi = (p+39)//2, p
    if not (p >= FIRST and n >= p*p and interval(n,p,lo)[0] <= q <= interval(n,p,hi)[1]):
        raise ValueError("outside this prime's interval")
    # First s whose upper endpoint reaches q.
    while lo < hi:
        mid = (lo+hi)//2
        if interval(n,p,mid)[1] >= q:
            hi = mid
        else:
            lo = mid+1
    s = lo
    first,last = krange(n,p,s)
    step = 4*s-6
    k = first+2*max(0, (F(p,s,first)-q+step-1)//step)
    check(k <= last, (p,s,k,last,q))
    e = (q-F(p,s,k))//2
    obj = Dense(n,m,p,s,k,e,(n-1-p*s+k)//2)
    obj.audit(check_prime=False)
    return obj


def witness(n, m):
    if n < 5 or m < minimum(n):
        raise ValueError("n must be at least 5 and m at least the saturation number")
    if m <= 2*n-5:
        return low_spec(n,m)
    q = 2*m-3*(n-1)
    p = prev_prime(min(isqrt(n), iroot3(3*q)))
    if p < FIRST:
        raise ValueError("not covered by the proved dense interval")
    obj = dense_for_prime(n,m,p)
    obj.audit()
    return obj.describe()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    args = parser.parse_args()
    try:
        print(json.dumps(witness(args.n,args.m), indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
