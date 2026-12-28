"""Independent checks of the partial triple systems and the attained edge counts."""
import argparse
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from spectrum import check
from triples import threshold, optimum, plan, blocks, pack, make
from runway import plan as auto, materialize
from extend import cut

report = []


def say(line):
    print(line,flush=True)
    report.append(line)


def packing():
    tested = count = 0
    for r in range(2,97):
        for k in range(1,r+1):
            fam = pack(list(range(r)),k)
            seen = set()
            for block in fam:
                check(len(set(block))==3 and max(block)<r and min(block)>=0,block)
                for x,y in combinations(sorted(block),2):
                    check(y>=k and (x,y) not in seen,(r,k,x,y))
                    seen.add((x,y))
            cost = comb(r,2)-comb(k,2)-2*len(fam)
            check(cost+k<=r*(r+5)//6,(r,k,cost))
            tested += 1
            count += len(fam)
    say(f"Triangle systems: {tested} holes, {count} triples, no repeated or forbidden pair.")


def targets():
    count = cutcases = merged = 0
    for q in range(4,129):
        for r in range(2,isqrt(6*q+5)+1):
            if r*(r+5)//6 > q:
                continue
            h = r-1
            top = min(r*r//2,(r*r+r+2*q)//4)
            for g in range(2*h,top+1):
                w = plan(q,h,g)
                b = blocks(w)
                k = w["k"]
                check(len(b)==q and all(1<=len(v)<=3 for v in b),w)
                check(sum(map(len,b))-q+k+(h-k)//2==g,w)
                check(sum(len(v)==3 for v in b)==w["triangles"],w)
                cutcases += w["omitted"]>0
                merged += w["triangles"]>0
                count += 1
            for bad in ((3*h+1)//2-1,top+1):
                try:
                    plan(q,h,bad)
                except ValueError:
                    continue
                raise AssertionError((q,h,bad))
    say(f"Recounted {count} gains through q=128, {merged} using triples, {cutcases} using cuts.")


def run(w):
    g,_ = make(w)
    check(w["n"]==len(g.adj) and w["m"]==g.size,w)
    g.audit(root=None)


def graphs():
    light = 0
    for q in (4,5,7,8,9,11,13,16,17,19):
        for h in range(q+1):
            for gain in range((3*h+1)//2,2*h+(h==0)):
                run(plan(q,h,gain))
                light += 1
    say(f"All pairs checked in {light} low-gain splits, including h=0 and h=q.")
    count = merged = 0
    for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32):
        for r in range(2,q+2):
            if threshold(r)>q:
                continue
            for v in range(2*(r-1),optimum(q,r)+1):
                w = plan(q,r-1,v)
                run(w)
                count += 1
                merged += w["triangles"]>0
    say(f"Every vertex pair checked in {count} graphs on 16 fields, {merged} using triples.")
    count = 0
    for q in (49,59,61,64,67,81):
        r = max(n for n in range(2,q) if threshold(n)<=q)
        for s in (r-1,r):
            b = optimum(q,s)
            for v in sorted({q+(s+1)//2+1,b-1,b}):
                run(plan(q,s-1,v))
                count += 1
    for v in (24,25,31,32,33,73,74,106,107,108):
        run(plan(64,16,v))
    say("Ten direct tests at order 4177 passed, including the minimum 135224 and maximum 135308.")
    w = auto(4177,135308)
    check(w["family"]=="triples" and w["triangles"]==36,w)
    g,_ = materialize(w)
    g.audit(root=None)
    say(f"All pairs checked in {count} larger graphs and automatic plan (4177,135308).")
    # Give two of the vertices of a triple a second common pole.
    w = plan(16,6,21)
    b = blocks(w)
    a = next(j for j,v in enumerate(b) if len(v)==3)
    x,y,_ = b[a]
    e = next(j for j,v in enumerate(b) if x in v and y not in v)
    g,_ = make(w)
    g.edge(16**2+e,16**2+16+y)
    try:
        g.audit(root=None)
    except AssertionError as err:
        check("4-cycle" in str(err),err)
    else:
        raise AssertionError("double coverage was not detected")
    g,_ = make(w)
    i,j = 16**2+a,16**2+16+x
    cut(g,i,j)
    check((i,j) in g.audit(saturated=False,root=None),"missing incidence escaped check")
    say("Negative controls passed: a repeated pair and a removed incidence were both detected.")


def all_splits(q,r):
    """Every C4-free labelled split, with the old graph off the hub fixed."""
    from check_gaps import extend_rows
    if r==0:
        yield (0,)*q
        return
    for rows in all_splits(q,r-1):
        # Two poles have no common old neighbour away from the deleted hub.
        # No new point is adjacent to an affine point. Checking the rows
        # on the poles and new vertices therefore suffices for a new C4.
        yield from extend_rows(rows)


def inspect_split(q, rows, old):
    from check_gaps import bits
    # A path of length three from a new point to another new point
    # or a pole cannot visit an affine point. Test these missing edges first.
    for i in range(q,len(rows)):
        reach = 0
        for v in bits(rows[i]):
            reach |= rows[v]
        for j in bits(((1<<i)-1) & ~rows[i]):
            if not (reach & rows[j]):
                return False
    # Rebuild the full graph and use an independent adjacency check.
    from spectrum import Graph
    g = Graph(len(old))
    g.adj = [s.copy() for s in old]
    for i in range(q,len(rows)):
        g.new(q*q+j for j in bits(rows[i]) if j<i)
    if g.audit(saturated=False,root=None):
        return False
    return True


def enumerate_splits():
    from collections import Counter
    from split import open_plane
    from poles import highest
    for q,r in ((4,1),(4,2),(4,3),(4,4),(5,3)):
        old = open_plane(q)
        free = 0
        values = Counter()
        for rows in all_splits(q,r):
            free += 1
            if inspect_split(q,rows,old.adj):
                edges = old.size + sum(x.bit_count() for x in rows)//2
                values[edges-highest(q)] += 1
        h = r-1
        check(values and min(values)==(3*h+1)//2 and max(values)<=optimum(q,r),(q,r,values))
        if threshold(r)<=q:
            check(set(values)==set(range((3*h+1)//2,optimum(q,r)+1)),(q,r,values))
        say(f"Complete splits q={q} r={r}: {free} C4-free, {sum(values.values())} saturated, "
            f"gain counts {sorted(values.items())}.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    packing()
    targets()
    graphs()
    enumerate_splits()
    say("PASS. Full-graph checks are independent of the Lean proof.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification/triples.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
