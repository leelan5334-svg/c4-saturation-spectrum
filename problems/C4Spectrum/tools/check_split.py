"""Arithmetic, full graph and negative tests for the two replacement constructions."""
import argparse
from pathlib import Path
from math import isqrt
from random import Random
from extend import cut
from poles import highest
from runway import plan, materialize, power_at_most
from spectrum import check
from split import (group_data, pairs_spec, pencil_spec, make, pencil_gain,
                   pencil_limit)

report = []
rng = Random(42184225)


def say(line):
    report.append(line)
    print(line,flush=True)


def parameters():
    count = 0
    for q in range(4,129):
        for h in range(1,q+1):
            top = min((h+1)**2//2,q+(h+2)//2)
            if h <= 24 or q % 16 == 0:
                try:
                    pairs_spec(q,h,(h+1)**2//2)
                    found = True
                except ValueError:
                    found = False
                check(found == (q >= h*(h+1)//2-((h+1)%2)),("sharp threshold",q,h))
            for r in range(2*h,top+1):
                w = pairs_spec(q,h,r)
                k = w["k"]
                red = k + (h-k)//2
                slots = h*(h+1)//2-k*(k-1)//2-w["omitted"]
                check(1<=k<=h and red+slots==r and slots==w["poles"]<=q,w)
                count += 1
    say(f"Recounted {count} pair assignments through q=128, including all guaranteed gains.")
    count = 0
    for q in (25,27,32,49,59,61,64,67,79,81,97,121,125,128,169,1024,65537,1000003):
        a = power_at_most(isqrt(q))
        for h in sorted({a+3,a+4,3*a+1,q-1,q,q+1,2*q+1,10*q}):
            tmax = pencil_limit(a,h)
            check(tmax>=1,(a,h))
            for t in sorted({1,tmax,(tmax+1)//2,rng.randint(1,tmax)}):
                cols = group_data(a,t)
                k = sum(cols)
                f = sum(x==1 for x in cols)
                bound = a*k-a*a+3*t+f//2+2+(3*(h-k)+1)//2
                check(k==a+1+2*t<=h and all(x%2 and x<=a for x in cols),cols)
                check(bound==pencil_gain(a,h,t),("top",q,h,t))
                if t>1:
                    check(bound-pencil_gain(a,h,t-1) in (2*a-1,2*a),("join",q,h,t))
                else:
                    check(0<=bound-3*h//2<=2*a+1,("base",q,h))
                for gain in (bound,max(3*h//2,bound-1),max(3*h//2,bound-2*a)):
                    w = pencil_spec(q,h,gain,a)
                    check(w["m"]==highest(q)+gain and w["pairs"]<=t,w)
                    check(w["discount"]+13<=q and w["discount"]<=2*a+1,w)
                    count += 1
    say(f"Recomputed {count} pencil targets over 18 field orders with h up to 10q.")


def run(w):
    g,root = make(w)
    check((len(g.adj),g.size)==(w["n"],w["m"]),w)
    g.audit(root=root)


def graphs():
    count = 0
    for q in (4,5,7,8,9,11,13,16,17,19,23,25,27):
        for h in range(1,q+1):
            for r in range(2*h,(h+1)**2//2+1):
                try:
                    w = pairs_spec(q,h,r)
                except ValueError:
                    check(r>q+(h+2)//2,("range",q,h,r))
                    continue
                run(w)
                count += 1
    say(f"All pairs checked in {count} pair constructions, all supported h and gains over 13 fields.")
    count = 0
    for q,a,h in ((25,5,8),(25,5,9),(25,5,25),(25,5,30),(27,5,27),(32,5,17)):
        for r in range(3*h//2,pencil_gain(a,h,pencil_limit(a,h))+1):
            run(pencil_spec(q,h,r,a))
            count += 1
    say(f"All pairs checked in {count} pencil graphs covering six full gain intervals, including h>q.")
    count = 0
    for q,a,h in ((49,7,49),(59,7,60),(64,8,57),(64,8,64),(67,8,67),(81,9,84)):
        t = pencil_limit(a,h)
        rmax = pencil_gain(a,h,t)
        for r in sorted({3*h//2,3*h//2+1,rmax,rmax-1,rmax-2,rmax-2*a+1,rmax-2*a}):
            run(pencil_spec(q,h,r,a))
            count += 1
    say(f"All pairs checked in {count} larger pencil graphs, both characteristics and the infinity group.")
    for n,m,f in ((4171,135260,"pairs"),(4218,135666,"pencil"),
                  (4225,135725,"pencil"),(4260,135777,"pencil")):
        w = plan(n,m)
        check(w["family"]==f,(n,m,w))
        g,root = materialize(w)
        check(len(g.adj)==n and g.size==m,w)
        g.audit(root=root)
    say("Four automatic plans passed, including (4218,135666), (4225,135725) and (4260,135777).")


def negative():
    for w in (pairs_spec(11,4,12),pencil_spec(25,25,122,5)):
        # Adding any absent edge must yield a C4. Removing any edge must
        # leave a nonedge without a three-edge path.
        g,_ = make(w)
        u = next(i for i in range(1,len(g.adj)) if i not in g.adj[0])
        g.edge(0,u)
        try:
            g.audit(root=None)
        except AssertionError as exc:
            check("4-cycle" in str(exc),exc)
        else:
            raise AssertionError("corrupted graph accepted")
        cut(g,0,u)
        v = min(g.adj[0])
        cut(g,0,v)
        check((0,v) in g.audit(saturated=False,root=None),"lost edge undetected")
    for f,args in ((pairs_spec,(4,4,12)),(pencil_spec,(25,25,50,6)),
                   (pencil_spec,(25,25,500,5)),(pencil_spec,(25,7,10,5))):
        try:
            f(*args)
        except ValueError:
            continue
        raise AssertionError(("invalid parameters accepted",args))
    say("Negative controls passed: 2 added edges, 2 removed edges, 4 inadmissible inputs.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    parameters()
    graphs()
    negative()
    say("PASS. All-pairs tests supplement the general Lean proofs.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification/split.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
