"""Independent arithmetic and actual graph tests for the finite interval."""
import argparse
from pathlib import Path
from random import Random
from poles import tables, highest
from runway import (PREVIOUS, bases, bound, plan, materialize, previous,
                    minimum, seed_spec, power_at_most)
from spectrum import check
from window_math import field, Rectangle, peak, foot, start, entry

report = []
rng = Random(42183393)


def say(line):
    report.append(line)
    print(line,flush=True)


def check_counts():
    tested = cases = 0
    for q in (3,4,5,7,8,9,11,13,16,17,19,23,25,27,32,49,64,67,81,121,125,128):
        mul,sub = tables(q)
        k = field(q)
        for i in range(q):
            for j in range(q):
                check((k.mul(i,j),k.sub(i,j)) == (mul[i][j],sub[i][j]),(q,i,j))
                cases += 1
        if q <= 17:
            triples = ((x,y,w) for x in range(q+1) for y in range(q+1) for w in range(q))
        else:
            triples = ((rng.randrange(q+1),rng.randrange(q+1),rng.randrange(q)) for _ in range(300))
        for x,y,w in triples:
            real = sum(sub[w][u] < y for u in range(x))
            check(k.pairs(x,y,w) == real,(q,x,y,w,real))
            tested += 1
    say(f"Cross-checked {cases} field products and differences, and {tested} prefix-pair counts over 22 fields.")


def check_cover():
    q = 23
    E = range(2,16)
    for a in range(q):
        for b in range(q):
            images = {(j-b)*(k-a)%q for j in E for k in E if j!=a and k!=b and j!=k}
            check(set(range(1,q)) <= images,(a,b))
    say("All 11638 nonzero right-hand sides for the 23-by-23 exceptional column cover passed.")


def check_bridges():
    top = 3387
    for q,s,b,t in bases():
        check(foot(q,s,b,t) <= top+1 and s*(q+1)+2 <= 3393,(q,s,top))
        top = peak(q,s)
    check(top == 145962,"base")
    for q in range(53,65):
        check(entry(q) <= top,("first",q))
    for p in PREVIOUS:
        field(p)
    for q in range(65,65537):
        p = previous(q)
        check(5*entry(q) <= 2*q**3 <= 5*peak(p,p),("bridge",p,q))
        # The difference for a join is affine in s. Check both ends.
        for s in (start(q),q-1):
            check(foot(q,s+1,3,(q-1)//2) <= peak(q,s),("join",q,s))
    say(f"Verified {len(list(bases()))} base windows, 53 to 64, and every one of the 65472 predecessor bridges through 65536.")


def check_prefixes():
    count = 0
    windows = list(bases())+[(q,s,3,(q-1)//2) for q in
        (59,61,64,67,81,97,121,125,128) for s in (start(q),q-1,q)]
    for q,s,b,t in windows:
        mul,sub = tables(q)
        f = Rectangle(q,s,b,t)
        deleted = set()
        area = list(f.deleted(b*t))
        check(len(set(area))==b*t,("rectangle",q,s))
        twice = 0
        for d in range(b*t+1):
            if d:
                a,u = area[d-1]
                check(sub[mul[a][a]][u] != u and u != 0 and s-b <= a < s,"forbidden")
                twice += 2*sum((c,sub[mul[a][c]][u]) in deleted for c in f.B)
                deleted.add((a,u))
            check(twice == f.arcs(d),(q,s,d,twice))
            for n in (s*(q+1)+2,s*(q+1)+3):
                spare = n+d-s*(q+1)-2
                arcs = q*s*s-(s if q%2 else q)+2*s*(q+1)-2*(s+1)*d+twice
                high = arcs+2+4*(spare%2)+6*(spare//2)-3*(n-1)
                check(high+2 == f.level(n,d),("level",q,s,d,n))
                if d:
                    check(0 <= f.level(n,d-1)-high-2 <= 2*q,("join",q,s,d))
                if d == b*t:
                    check(high+2-2*q <= foot(q,s,b,t),("last",q,s))
            count += 1
    say(f"Recounted induced edges for {count} nested deletions in {len(windows)} frames, both padding parities.")


def check_selection():
    count = 0
    def prove(n,m):
        nonlocal count
        w = plan(n,m)
        check(w["n"] == n and w["m"] == m and w["family"]=="frame",(n,m,w))
        s,q,d = w["s"],w["q"],w["deleted"]
        e = q*s*s-(s if q%2 else q)+2*s*(q+1)
        check(s*(q+1)+2-d+2*w["pad"]+w["cap"] == n,("order",w))
        check(e//2-(s+1)*d+w["induced"]+2-w["k"]+3*w["pad"]+2*w["cap"] == m,("size",w))
        count += 1
    for n in (3393,3394):
        for q,s,b,t in bases():
            for x in (foot(q,s,b,t),peak(q,s)):
                m = (x+3*(n-1))//2
                if m > 2*n-5:
                    prove(n,m)
    for q in (59,61,64,67,83,97,121,128,257,1024,65537,65539,131072,1000003):
        check(power_at_most(q)==q,("power",q))
        for n in (q*q,q*q+1,q*q+q,q*q+q+1):
            for m in (2*n-4,bound(n),*(rng.randint(2*n-4,bound(n)) for _ in range(6))):
                prove(n,m)
    for n,m in ((65537**3,2*65537**3-4),(10**12+39,10**16),(10**15+1,10**20)):
        prove(n,m)
    say(f"Verified counts in {count} compact plans, including large fields and n=10^15+1. No large graph allocated.")


def check_graphs():
    pairs = set()
    for n in (3393,3394):
        pairs.update((n,m) for m in (minimum(n),2*n-5,2*n-4,bound(n),78069))
    for q,s,b,t in list(bases())[:8]:
        for target in (foot(q,s,b,t),peak(q,s)):
            n = 3393+target%2
            m = (target+3*(n-1))//2
            pairs.add((n,m))
            # Directly exercise the designated frame even in an overlap.
            spec = Rectangle(q,s,b,t).pick(n,m)
            g,root = materialize(spec)
            g.audit(root=root)
    for q in (59,64,67):
        N,E = q*q+q+1,highest(q)
        for d in (0,1,2,q//2,q-1,q):
            n = N-d
            pairs.update((n,m) for m in (bound(n),E-(q+1)*d-q,E-(q+1)*d-q-1))
        pairs.update((N,m) for m in (E-q+1,E-q+2,E))
        for h in (1,q):
            pairs.update((N+h,E+2*h+r) for r in (-q-1,-q,-1,0))
        if q >= 64:
            for h in (2,11,13,57,q):
                e = seed_spec(h)[0]
                pairs.update((N+h,E+2*h+r) for r in {1,max(1,e-1),e})
    families = set()
    for n,m in sorted(pairs):
        w = plan(n,m)
        g,root = materialize(w)
        g.audit(root=root)
        families.add(w["family"])
    say(f"Checked every pair of vertices in {len(pairs)} prescribed graphs plus 16 special transitions.")
    say("Families: "+", ".join(sorted(families))+".")
    say("Key witnesses: (3393, 6782), (3393, 75262), (4161, 135138), (4161, 135200), (4218, 135538).")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    check_counts()
    check_cover()
    check_bridges()
    check_prefixes()
    check_selection()
    check_graphs()
    say("PASS. Finite tests only. The general statements are verified independently in Lean.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification/runway.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
