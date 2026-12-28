"""Independent small-graph, deletion, boundary and compact-certificate checks."""
import argparse
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from spectrum import (P0, FIRST, ACTIVE, Dense, F, check, dense_for_prime, explicit_affine,
                      interval, krange, low_graph, minimum, next_prime, prev_prime, prime,
                      removal_counts, removed_points, skeleton, witness)

ROOT = Path(__file__).resolve().parents[1]
rng = Random(20261227)
report = []


def say(s):
    print(s, flush=True)
    report.append(s)


def low():
    count = 0
    for n in range(5, 101):
        for m in range(minimum(n), 2*n-4):
            g = low_graph(n, m)
            g.audit()
            count += 1
    say(f"Small rooted graphs: all {count} pairs with 5 <= n <= 100, b(n) <= m <= 2n-5.")
    for t in range(4, 60, 2):
        g = skeleton(t, original=True)
        bad = g.audit(saturated=False)
        check(bad == [(3+t,2+2*t)], (t, bad))
    say("Negative control: original alternating matching for each even t=4,...,58 "
        "misses exactly the nonedge b_1 b_t. Modified construction passes.")


def affine():
    count = 0
    for p in (7, 11, 13, 17, 19, 23):
        for s in range((p+7)//2,p+1):
            for rep in range(3):
                active = rng.sample(range(1,s),s-(p+7)//2)
                deleted = {(a,u) for a,u in product(active,range(p)) if rng.randrange(3) <= rep}
                graph = explicit_affine(p,s,deleted)
                graph.audit()
                check(len(graph.adj) == 1+p*s-len(deleted), (p,s))
                reduced = sum(s-((2*u-a*a)%p == 0) for a,u in deleted)
                internal2 = sum((b,(a*b-u)%p) in deleted and (b,(a*b-u)%p) != (a,u)
                                for a,u in deleted for b in active)
                check(graph.size == (p*s*s-s)//2+p-reduced+internal2//2, (p,s,deleted))
                graph.pad(2)
                graph.audit()
                count += 1
    say(f"Affine model: {count} actual small induced graphs checked before/after padding, "
        "including deleted diagonal points and empty nonessential columns.")


def deleted():
    check(prime(P0) and prime(FIRST), "threshold not prime")
    for p, k, e in [(FIRST,FIRST,0), (FIRST,FIRST,2*FIRST), (FIRST,2*FIRST+1,2*FIRST-1),
                    (P0,P0,0), (P0,P0,15), (P0,2*P0+1,2*P0),
                    (P0,112345,123457), (next_prime(P0+1),P0+5,65535)]:
        R = set(removed_points(p,k,e))
        check(len(R) == k and all(a in ACTIVE and 0 <= y < p and (2*y-a*a)%p for a,y in R),
              (p,k,e,"points"))
        # Check by calculating each neighbour from y+y'=ab. No classification by blocks.
        twice = sum((b,(a*b-y)%p) in R for a,y in R for b in ACTIVE)
        check(twice == 2*e, (p,k,e,twice))
        say(f"Actual deletion set: p={p}, k={k}, induced edges={twice//2}, no diagonal points.")
    for e in range(2*P0+1):
        for k in (P0, 2*P0+1):
            r,u,v,fill = removal_counts(P0,k,e)
            check(16*u+v == e and 16*r+16+u+v+fill == k, (k,e))
    say(f"All {2*P0+1} choices of e checked at both k endpoints for p={P0}.")


def endpoints():
    n0 = P0**3
    count = 0
    for n in (n0,n0+1):
        prior = None
        p = P0
        for s in range((p+39)//2, p+1):
            first,last = krange(n,p,s)
            lo,hi = interval(n,p,s)
            check((n-1-p*s+first)%2 == (n-1-p*s+last)%2 == 0, (n,p,s))
            check(p <= first <= p+1 and 2*p <= last <= 2*p+1 and (last-first)%2 == 0, s)
            check((lo-n+1)%2 == (hi-n+1)%2 == 0, (lo,hi,n))
            check(hi-lo == (last-first)*(2*s-3)+4*p and 4*s-6 < 4*p, s)
            if prior:
                check(prior[0] <= lo <= prior[1] < hi, (s,prior,(lo,hi)))
            else:
                check(3*lo <= p**3, lo)
            prior = (lo,hi)
            count += 1
        check(prior[1] >= p**3-5*p**2, prior)
    say(f"Exact arithmetic: {count} column intervals at p={P0}, both parities, no gaps.")
    # Compare the closed form with direct constructions at endpoints and interior grid values.
    count = 0
    for p in (P0,next_prime(P0+1),next_prime(90000),next_prime(250000)):
        for n in (p*p, p*p+1, p**3, p**3+1):
            lo, hi = interval(n,p,(p+39)//2)[0], interval(n,p,p)[1]
            for q in (lo,lo+2,hi-2,hi,*(lo+2*rng.randrange((hi-lo)//2+1) for _ in range(50))):
                m = (q+3*(n-1))//2
                obj = dense_for_prime(n,m,p)
                obj.audit(check_prime=False)
                check(F(p,obj.s,obj.k)+2*obj.e == q, obj)
                count += 1
    say(f"Single-prime inverse construction: {count} exact boundary/interior certificates checked.")
    count = 0
    threshold = (P0**3+84+11)//12
    first = (FIRST**3+2)//3+7
    check(first <= threshold, (first,threshold))
    for n in (first,first+1,threshold,threshold+1,n0,n0+1,n0+10**9,10**15,10**16+1):
        P = prev_prime(isqrt(n))
        top = (3*(n-1)+P**3-5*P**2)//2
        for m in (2*n-4, 2*n-3, top-1, top, *(rng.randrange(2*n-4,top+1) for _ in range(12))):
            data = witness(n,m)
            obj = Dense(**{key:data[key] for key in Dense.__dataclass_fields__})
            obj.audit()
            count += 1
    say(f"Global inverse construction: {count} compact certificates, including n={first}, {threshold}, {n0} and "
        "the first integer beyond 2n-5. Large graphs were not materialized.")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    args = p.parse_args()
    low()
    affine()
    deleted()
    endpoints()
    say("PASS. These finite checks supplement the mathematical proof.")
    if args.record:
        (ROOT / "verification" / "construction.txt").write_text("\n".join(report)+"\n",encoding="utf-8")
