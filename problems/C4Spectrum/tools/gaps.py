"""Find a saturated edge count just above a threshold, keeping the same order.

For n >= 5, start with any C4-free graph with more than r edges, where
r >= floor((3n-5)/2). Return a C4-saturated graph of size m satisfying
r < m and (m-r)^2+3 <= n. Only Python's standard library is needed.
"""
from argparse import ArgumentParser
from spectrum import Graph, check, low_graph, minimum


def copy_graph(g):
    other = Graph(len(g.adj))
    other.adj = [set(row) for row in g.adj]
    return other


def complete(g):
    """Extend any C4-free graph on these vertices. Never change the input."""
    trial = copy_graph(g)
    for u,v in trial.audit(saturated=False,root=None):
        # A pair with a three-step path cannot become eligible later.
        if not any(trial.adj[w] & trial.adj[v] for w in trial.adj[u]):
            trial.edge(u,v)
    trial.audit(root=None)
    return trial


def change(g):
    """Increase the maximum degree. Also return the vertices and local bounds."""
    n = len(g.adj)
    v = max(range(n),key=lambda x: len(g.adj[x]))
    outer = set(range(n)) - g.adj[v] - {v}
    if not outer:
        raise ValueError("a universal vertex has already been reached")
    u = min(outer,key=lambda x: (len(g.adj[x] & outer),x))
    d = len(g.adj[u] & outer)
    check(d*(d-1)+1 <= len(outer) and len(g.adj[u]) <= d+1, "local degree bound")
    trial = copy_graph(g)
    for a in trial.adj[u]:
        trial.adj[a].remove(u)
    trial.adj[u].clear()
    trial.edge(u,v)
    trial = complete(trial)
    check(len(trial.adj[v]) > len(g.adj[v]), "maximum degree did not increase")
    loss = g.size-trial.size
    check(loss <= d and (loss <= 0 or loss**2+3 <= n), "loss bound")
    return trial,(v,u,d,loss)


def nearby(g,r):
    """Return a witness and trace. A trace row is (m, v, u, d, m-m_next)."""
    n = len(g.adj)
    if not (n >= 5 and minimum(n) <= r < g.size):
        raise ValueError("require n >= 5 and b(n) <= r < size of the given C4-free graph")
    g = complete(g)
    trace = []
    if r < 3*(n-1)//2:
        if n == 5:
            out = Graph(1)
            out.pad(2)
        else:
            out = low_graph(n,r+1)
        out.audit(root=None)
        check(out.size == r+1,"low step")
        return out,trace
    while g.size > r:
        more,data = change(g)
        trace.append((g.size,*data))
        if more.size <= r:
            check((g.size-r)**2+3 <= n and len(trace) <= n-1, "short step")
            return g,trace
        g = more
    raise AssertionError("unexpected empty search")


if __name__ == "__main__":
    from poles import construct
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("q",type=int,help="start from the polarity graph of this prime power")
    ap.add_argument("r",type=int,help="strict lower threshold for the output size")
    args = ap.parse_args()
    if not 3 <= args.q <= 32:
        ap.error("the demonstration is intended for prime powers between 3 and 32")
    try:
        seed = construct(args.q)
        result,steps = nearby(seed,args.r)
    except ValueError as exc:
        ap.error(str(exc))
    n = len(result.adj)
    print(f"Order {n}. Starting size {seed.size}. Threshold {args.r}.")
    if steps:
        print(f"Steps {len(steps)}. Last transition {steps[-1]}.")
    result.audit(root=None)
    print(f"PASS. Size {result.size}. Difference {result.size-args.r}. "
          f"Squared difference plus 3 = {(result.size-args.r)**2+3} <= {n}.")
