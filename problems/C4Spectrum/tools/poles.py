"""Explicit small projective-plane examples for the near-extremal interval.

Only the standard library is used. The graph is materialized, so this program
is for modest prime powers. The proof for arbitrary q is in 极值附近.md.
"""
import argparse
from functools import lru_cache
from itertools import product
from math import isqrt
from spectrum import Graph, check


def decompose(q):
    if q < 2:
        raise ValueError("q must be a prime power")
    p = next((d for d in range(2, isqrt(q)+1) if q % d == 0), q)
    v, e = q, 0
    while v % p == 0:
        v //= p
        e += 1
    if v != 1:
        raise ValueError("q must be a prime power")
    return p, e


def rem(poly, divisor, p):
    """Polynomial remainder, monic divisor, coefficients low degree first."""
    a = list(poly)
    d = len(divisor)-1
    for i in range(len(a)-1, d-1, -1):
        x = a[i]
        if x:
            for j, c in enumerate(divisor):
                a[i-d+j] = (a[i-d+j] - x*c) % p
    return a[:d]


def irreducible(p, e):
    tests = [b+(1,) for d in range(1,e//2+1)
             for b in product(range(p), repeat=d) if b[0]]
    for a in product(range(p), repeat=e):
        f = a+(1,)
        if a[0] and all(any(rem(f,g,p)) for g in tests):
            return f
    raise ArithmeticError("irreducible polynomial missing")


@lru_cache(None)
def tables(q):
    p,e = decompose(q)
    F = range(q)
    if e == 1:
        return ([[x*y%q for y in F] for x in F], [[(x-y)%q for y in F] for x in F])
    modulus = irreducible(p,e)
    digits = [[(x//(p**i))%p for i in range(e)] for x in F]

    def encode(vec):
        return sum(x*p**i for i,x in enumerate(vec))

    def mult(x,y):
        a = [0]*(2*e-1)
        for i,s in enumerate(digits[x]):
            for j,t in enumerate(digits[y]):
                a[i+j] = (a[i+j]+s*t)%p
        return encode(rem(a,modulus,p))

    mul = [[mult(x,y) for y in F] for x in F]
    sub = [[encode([(a-b)%p for a,b in zip(digits[x],digits[y])]) for y in F] for x in F]
    check(all(len(set(row)) == q for row in mul[1:]), ("field", q, modulus))
    return mul,sub


def highest(q):
    return q*(q+1)**2//2


def data(q, t):
    """Use 3t distinct nonzero columns in t groups, leave column 0 untouched."""
    check(0 <= t and 3*t < q, ("not enough columns", q, t))
    return [(3*i+1,3*i+2,3*i+3) for i in range(t)]


def deletions(q):
    """The admissible nested list for the six-group construction."""
    r = q//16
    check(q- r > 18, ("need six groups and spare columns",q))
    return [(a,u) for a in range(q-r,q) for u in range(1,q//4+1)]


def losses(q):
    """T[k] = number of old edges lost when the first k ordinary points go."""
    mul,sub = tables(q)
    killed = set()
    result = [0]
    for a,u in deletions(q):
        # Distinct earlier neighbours only, independent of the star sizes.
        old = sum((b,sub[mul[a][b]][u]) in killed for b in range(q-q//16,q))
        diag = sub[mul[a][a]][u] == u
        result.append(result[-1]+q+1-int(diag)-old)
        killed.add((a,u))
    return result


def construct(q, sizes=(), k=0, cap=False, padding=None):
    """Return a labelled graph. Vertex 0 is (0,0). A zero size is permitted.

    With cap=True the hub is replaced by a cap at (0,0) and pole 0.
    Otherwise delete k ordinary points and attach padding triangles there.
    The default k//2 preserves the original order when k is even.
    """
    mul,sub = tables(q)
    F = range(q)
    groups = data(q,len(sizes))
    if padding is None:
        padding = k//2
    check(padding >= 0 and (not cap or (not sizes and k == padding == 0)), "parameters")
    dead = set()
    if k:
        schedule = deletions(q)
        check(0 < k <= len(schedule) and len(sizes) == 6, (q,sizes,k))
        dead = set(schedule[:k])
    ids = {(a,u):i for i,(a,u) in enumerate((a,u) for a in F for u in F if (a,u) not in dead)}
    base = len(ids)
    hub = base+q
    G = Graph(base+q+int(not cap))
    U = [set(F) for _ in F]
    off = set()
    for (a,b,c),s in zip(groups,sizes):
        check(0 <= s <= q-2, ("size",s))
        # The retained affine neighbours contain ordinate 0 on all three
        # columns whenever s>0. This is needed only for triangle padding.
        U[a] = set([x for x in F if x not in {mul[a][b],mul[a][c]}][:s])
        for j in (b,c):
            U[j] = set(F)-{sub[mul[a][j]][x] for x in U[a]}
            G.edge(base+a,base+j)
        off.add(c)
    for (a,u),i in ids.items():
        if u in U[a]:
            G.edge(i,base+a)
        for b in F:
            j = ids.get((b,sub[mul[a][b]][u]))
            if j is not None and i < j:
                G.edge(i,j)
    if cap:
        G.new([0,base])
    else:
        for a in F:
            if a not in off:
                G.edge(hub,base+a)
    G.pad(padding)
    return G


def split(total, t, lo, hi):
    check(t*lo <= total <= t*hi, ("split",total,t,lo,hi))
    v = total - t*lo
    sizes = []
    for _ in range(t):
        give = min(hi-lo,v)
        sizes.append(lo+give)
        v -= give
    return tuple(sizes)


def intervals(q):
    """Return (least loss, greatest loss, groups, deletions, min s, max s)."""
    h, a = (q-1)//2, (q+7)//8
    for t in range(1,7):
        b = q-2 if t == 1 else h
        if 3*t < q:
            yield t*(q-1), t*(q-1+b), t, 0, 0, b
    if q >= 64:
        L = losses(q)
        for k in range(0,len(L),2):
            offset = 6*(q-1)+L[k]-3*(k//2)
            yield offset+6*a, offset+6*h, 6,k,a,h


def pick(q, deficit):
    if deficit == 0:
        return dict()
    if deficit == q-2:
        return dict(cap=True)
    for low,high,t,k,a,b in intervals(q):
        if low <= deficit <= high:
            return dict(sizes=split(t*a+deficit-low,t,a,b),k=k)
    raise ValueError("outside the implemented intervals, no assertion of nonexistence")


def example(q, deficit):
    spec = pick(q,deficit)
    graph = construct(q,**spec)
    check(len(graph.adj) == q*q+q+1 and graph.size == highest(q)-deficit,
          ("count",q,deficit,spec,graph.size))
    graph.audit(root=0 if spec.get("k") or spec.get("cap") else None)
    return spec, graph


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("q",type=int)
    ap.add_argument("deficit",type=int,help="edges below q(q+1)^2/2")
    args = ap.parse_args()
    if not 7 <= args.q <= 128:
        ap.error("this explicit small-graph demonstration uses q between 7 and 128")
    try:
        info, graph = example(args.q,args.deficit)
    except ValueError as exc:
        ap.error(str(exc))
    print("Parameters",info)
    print("PASS. Order",len(graph.adj),"size",graph.size,"with all pairs checked.")
