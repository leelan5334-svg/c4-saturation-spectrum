"""Explicit C4-saturated replacements of one absolute point.

The 'pairs' construction uses one pole for each permitted pair of new
vertices. The 'pencil' construction uses a second finite field of order a.
The word gain always refers to the unmodified count E_q.
"""
import argparse
from itertools import combinations
from poles import construct, decompose, highest, tables
from spectrum import check
from extend import cut


def open_plane(q):
    g = construct(q)
    z = q*q+q
    check(len(g.adj)==z+1 and len(g.adj[z])==q,"unexpected hub")
    for x in g.adj.pop():
        g.adj[x].remove(z)
    return g


def layer(k,t):
    return 2*k+t+k*t+t*t//2


def pairs_spec(q,h,gain):
    if not (1 <= h and 2*h <= gain <= (h+1)**2//2):
        raise ValueError("outside the split range")
    # Largest k such that this layer reaches the target.
    lo,hi = 1,h
    while lo < hi:
        k = (lo+hi+1)//2
        if layer(k,h-k) >= gain:
            lo = k
        else:
            hi = k-1
    k,t = lo,h-lo
    d = layer(k,t)-gain
    check(0 <= d < k and (t or not d),"missing pairs")
    poles = gain-k-t//2
    if poles > q:
        raise ValueError("more pair labels than poles")
    return dict(family="pairs",n=q*q+q+1+h,m=highest(q)+gain,
                q=q,h=h,k=k,omitted=d,poles=poles)


def pairs(w):
    q,h,k,d = w["q"],w["h"],w["k"],w["omitted"]
    g = open_plane(q)
    x = [g.new([]) for _ in range(h+1)]
    for i in range(1,k+1):
        g.edge(x[0],x[i])
    for j in range((h-k)//2):
        g.edge(x[k+1+j],x[h-j])
    a = 0
    for i,j in combinations(range(h+1),2):
        if 1 <= i <= k and (j <= k or (j == k+1 and i <= d)):
            continue
        g.edge(q*q+a,x[i])
        g.edge(q*q+a,x[j])
        a += 1
    check(a == w["poles"],"pair labels")
    for b in range(a,q):
        g.edge(q*q+b,x[0])
    return g,None


def group_data(a,t):
    # One point at infinity, a finite groups. Fill the infinity group last.
    cap = (a-1)//2
    check(1 <= t <= (a+1)*cap,("groups",a,t))
    return [1+2*min(cap,max(0,t-cap*i)) for i in range(a+1)]


def pencil_gain(a,h,t):
    # a+1+2t active vertices. The switch supplies one further point.
    singles = a+1-(t+(a-1)//2-1)//((a-1)//2)
    spare = h-(a+1+2*t)
    return a*(1+2*t)+3*t+singles//2+2+(3*spare+1)//2


def pencil_limit(a,h):
    return min((a+1)*((a-1)//2),(h-a-1)//2)


def pencil_spec(q,h,gain,a):
    if not (a>=5 and a*a<=q and h>=a+3):
        raise ValueError("require a >= 5, a^2 <= q and h >= a+3")
    decompose(a)
    lo,hi = 1,pencil_limit(a,h)
    if not 3*h//2 <= gain <= pencil_gain(a,h,hi):
        raise ValueError("outside the pencil range")
    while lo < hi:
        t = (lo+hi)//2
        if pencil_gain(a,h,t) >= gain:
            hi = t
        else:
            lo = t+1
    d = pencil_gain(a,h,lo)-gain
    check(0 <= d <= 2*a+1 and d+13 <= q,("switch",q,a,h,lo,d))
    return dict(family="pencil",q=q,a=a,h=h,pairs=lo,discount=d,
                n=q*q+q+1+h,m=highest(q)+gain)


def switch(g,q,d):
    """Insert w and make the net change in the old edge count exactly 2-d."""
    old = g.size
    A = list(range(2,2+(d+1)//2))
    U = A if d%2 else [0]+A
    neg = tables(q)[1][0]
    for u in U:
        cut(g,q+u,neg[u])
        if u != U[0]:
            cut(g,q+u,q*q+1)
        if u:
            cut(g,q+u,u*q)
    g.new([q*q,0,*(q+u for u in U)])
    check(g.size == old+2-d,("switch count",d))


def pencil(w):
    a,q,t,h,d = (w[x] for x in ("a","q","pairs","h","discount"))
    g = open_plane(q)
    groups = group_data(a,t)
    xs = [[g.new([]) for _ in range(size)] for size in groups]
    single = []
    for group in xs:
        if len(group)==1:
            single.append(group[0])
        else:
            for j in range(1,len(group),2):
                g.edge(group[0],group[j])
                g.edge(group[0],group[j+1])
                g.edge(group[j],group[j+1])
    for i in range(0,len(single)-1,2):
        g.edge(single[i],single[i+1])
    # Pole (m,b) sees x=mi+b in finite group i, and x=m at infinity.
    mul,sub = tables(a)
    for m in range(a):
        for b in range(a):
            pole = q*q+m*a+b
            for i in range(a):
                v = sub[mul[m][i]][sub[0][b]]
                if v < groups[i]:
                    g.edge(pole,xs[i][v])
            if m < groups[-1]:
                g.edge(pole,xs[-1][m])
    for i in range(a*a,q):
        g.edge(q*q+i,xs[-1][0])
    switch(g,q,d)
    pad,cap = divmod(h-sum(groups),2)
    if cap:
        g.new([q*q,xs[0][0]])
    # Make the pole (0,0) vertex 0 before using Graph.pad.
    a0 = q*q
    def swap(x):
        return 0 if x==a0 else a0 if x==0 else x
    g.adj = [{swap(x) for x in g.adj[swap(i)]} for i in range(len(g.adj))]
    g.pad(pad)
    return g,0


def make(w):
    g,root = pairs(w) if w["family"]=="pairs" else pencil(w)
    check(len(g.adj)==w["n"] and g.size==w["m"],(w,len(g.adj),g.size))
    return g,root


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q",type=int)
    parser.add_argument("h",type=int)
    parser.add_argument("gain",type=int)
    parser.add_argument("--field",type=int,help="second field order for the pencil construction")
    args = parser.parse_args()
    if not (4<=args.q<=128 and 1<=args.h<=2*args.q):
        parser.error("demonstration requires 4 <= q <= 128 and 1 <= h <= 2q")
    try:
        decompose(args.q)
        if args.field is not None:
            params = pencil_spec(args.q,args.h,args.gain,args.field)
        else:
            params = pairs_spec(args.q,args.h,args.gain)
    except ValueError as exc:
        parser.error(str(exc))
    print(params)
    g,root = make(params)
    g.audit(root=root)
    print(f"PASS. Order {len(g.adj)} size {g.size} with all pairs checked.")
