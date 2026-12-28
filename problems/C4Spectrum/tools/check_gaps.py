"""Independent labelled enumeration and tests for the fixed-order gap bound."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path
from gaps import change, complete, nearby
from poles import construct
from spectrum import Graph, check, minimum

report = []


def say(line):
    report.append(line)
    print(line,flush=True)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def extend_rows(rows):
    """Append a vertex with any neighbourhood whose pairs have no common neighbour."""
    n = len(rows)
    blocked = [sum(1<<j for j in range(i) if rows[i] & rows[j]) for i in range(n)]
    masks = [0]
    for i,forbidden in enumerate(blocked):
        masks += [m | (1<<i) for m in masks if not m & forbidden]
    for m in masks:
        yield tuple(row | (((m>>i)&1)<<n) for i,row in enumerate(rows))+(m,)


def all_free(n):
    if not n:
        yield ()
        return
    for prev in all_free(n-1):
        yield from extend_rows(prev)


def saturated(rows):
    # Directly look for an edge between the two neighbour sets of every nonedge.
    for i,row in enumerate(rows):
        missing = ((1<<i)-1) & ~row
        if not missing:
            continue
        reach = 0
        for w in bits(row):
            reach |= rows[w]
        if any(not (rows[j] & reach) for j in bits(missing)):
            return False
    return True


def materialize(rows):
    g = Graph(len(rows))
    g.adj = [set(bits(row)) for row in rows]
    return g


def count_credits(rows):
    # Work with ordinary sets. Give two units per edge as in the paper proof.
    g = materialize(rows)
    adj = g.adj
    V = set(range(len(rows)))
    leaves = {x for x in V if len(adj[x]) == 1}
    two = {x for x in V if len(adj[x]) == 2}
    plain = {x for x in two if all(not adj[y] & adj[x] for y in adj[x])}
    if not (leaves or two):
        check(2*g.size >= 3*len(rows),"large minimum degree")
        return "high"
    o = min(leaves or plain or two)
    core = {o} | adj[o]
    mid = {x for x in V-core if adj[x] & core}
    last = V-core-mid
    low = {x for x in last if len(adj[x]) <= 2}
    points = [len(row) for row in adj]
    for y in mid:
        for x in adj[y] & core:
            points[x] -= 1
            points[y] += 1
        for z in adj[y] & low:
            points[y] -= 1
            points[z] += 1
    bad = {x for x in V-core if points[x]<3}
    check(sum(points)==2*g.size and all(points[x]>=2 for x in V-core),"credits")
    check(all(adj[x] & mid for x in last),"third layer")
    if leaves:
        check(bad <= leaves and len(bad)<=2 and len(leaves)<=3,"leaf case")
        label = "leaf"
    elif plain:
        check(not bad,"open neighbourhood case")
        label = "open"
    else:
        check(bad <= mid and len(bad)<=3,"triangle case")
        check(all(x == y or x in adj[y] for x in bad for y in bad),"supporting clique")
        check(all(any(len(adj[u]) == 2 and any(adj[w] == {u,x} for w in adj[u]-{x})
                      for u in adj[x]) for x in bad), "pendant triangles")
        label = "triangle"
    check(sum(points)+6 >= 3*len(rows),"minimum bound")
    return label


def enumerated(stop):
    for n in range(5,stop+1):
        free_count = 0
        hist,labels = Counter(),Counter()
        seed = None
        for rows in all_free(n):
            free_count += 1
            if not saturated(rows):
                continue
            m = sum(row.bit_count() for row in rows)//2
            hist[m] += 1
            labels[count_credits(rows)] += 1
            if seed is None or seed.size < m:
                seed = materialize(rows)
        sizes = sorted(hist)
        check(sizes[0]==minimum(n) and all((b-a)**2+3<=n for a,b in zip(sizes,sizes[1:])),
              ("spectrum",n,sizes))
        for r in range(minimum(n),seed.size):
            out,_ = nearby(seed,r)
            check(out.size in hist and r < out.size <= r+isqrt(n-3),"search")
        say(f"n={n}: {free_count} labelled C4-free graphs. Saturated counts {dict(sorted(hist.items()))}.")
        if labels:
            say("  Credit checks by case "+str(dict(sorted(labels.items())))+".")


def walks():
    count = gaps = 0
    for q in (3,4,5,7,8,9,11,13):
        f = construct(q)
        n = len(f.adj)
        start = f.size
        cap = 3*(n-1)//2
        local = []
        while f.size > cap:
            trial,(v,u,d,loss) = change(f)
            check(len(trial.adj)==n and trial.size == f.size-loss and
                  len(trial.adj[v]) > max(map(len,f.adj)),("transition",q,v,u))
            if loss>0:
                gaps += loss
                check(loss <= d and loss**2+3 <= n,("step range",q,loss))
            local.append(loss)
            count += 1
            f = trial
        check(len(local)<n and f.size>=minimum(n) and sum(local)==start-f.size,"end")
        say(f"q={q}, n={n}: {start} to {f.size} in {len(local)} steps, largest drop {max(local)}.")
    say(f"Verified all pairs after {count} fixed-order transitions, crossing {gaps} thresholds with multiplicity.")


def nonsaturated():
    from extend import from_seed
    seed = construct(3)
    for a in (0,1,2,3):
        b = min(seed.adj[a])
        seed.adj[a].remove(b)
        seed.adj[b].remove(a)
    check(seed.audit(saturated=False,root=None),"negative control")
    old = tuple(frozenset(row) for row in seed.adj)
    out = complete(seed)
    check(out.size>=seed.size and tuple(frozenset(row) for row in seed.adj)==old,"seed mutated")
    count = 0
    for q in (16,17):
        for r in range(seed.size+1):
            g = from_seed(q,len(seed.adj),seed,r)
            g.audit(root=None)
            count += 1
    say(f"An unsaturated 13-vertex seed with {seed.size} edges passed all {count} lifts.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--through",type=int,choices=[7,8],default=8)
    args = parser.parse_args()
    enumerated(args.through)
    walks()
    nonsaturated()
    say("PASS. Finite checks only. The general bound is proved in Lean.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification/gaps.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
