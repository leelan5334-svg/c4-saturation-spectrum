"""Check the near-extremal construction by full adjacency and independent path tests."""
import argparse
from pathlib import Path
from poles import construct, example, highest, intervals, losses, tables
from spectrum import check

report = []


def say(s):
    print(s,flush=True)
    report.append(s)


def test_base():
    total = 0
    for q in (7,8,9,11,13,16,17,19,23,25,27,29,31,32):
        # Includes the unmodified graph, the cap, an empty centre, a
        # singleton centre and all the larger centre sizes for one group.
        for d in (0,*range(q-2,2*q-2)):
            example(q,d)
            total += 1
        mul,sub = tables(q)
        # Direct field check of the row count including the characteristic-2 case.
        loops = sum(sub[mul[a][a]][u] == u for a in range(q) for u in range(q))
        check(loops == q,("absolute points", q, loops))
    say(f"All {total} single-group and endpoint graphs passed, for 14 prime powers q=7,...,32 (selected orders).")


def test_groups():
    total = 0
    for q in (8,9,11,13,16,17,19,23,25,27,31,32):
        h = (q-1)//2
        for t in range(2,min(6,(q-1)//3)+1):
            for sizes in [(0,)*t,(1,)*t,(h,)*t,tuple((0,1,h)[i%3] for i in range(t))]:
                G = construct(q,sizes)
                check(G.size == highest(q) - t*(q-1) - sum(sizes),("multiple",q,sizes))
                G.audit(root=None)
                total += 1
        end = q-2
        for low,high,t,k,a,b in intervals(q):
            check(end+1 >= low and high == low+t*(b-a), (q,low,high,end))
            end = max(end,high)
    say(f"All {total} multiple-group graphs passed, including empty and singleton centres and the largest permitted sizes.")


def test_deletions():
    count = 0
    for q in (64,67):
        E = highest(q)
        L = losses(q)
        end = q-2
        windows = 0
        for low,high,t,k,a,b in intervals(q):
            check(low <= end+1 and high-low == t*(b-a), ("gap",q,low,high,end))
            if k:
                check(2*(q-q//16) <= L[k]-L[k-2] <= 2*(q+1), (q,k,L))
                windows += 1
            end = max(end,high)
        check(200*end >= q**3,("terminal",q,end))
        for k in (2, len(L)//2, len(L)-1):
            k -= k%2
            for sizes in [((q+7)//8,)*6, ((q-1)//2,)*6]:
                G = construct(q,sizes,k)
                check(len(G.adj) == q*q+q+1, (q,k))
                check(G.size == E-6*(q-1)-sum(sizes)-L[k]+3*(k//2), (q,k,sizes))
                G.audit()
                count += 1
        for d in (q-2, q-1, q, 2*q-3, 2*q-2, q**3//200, end):
            example(q,d)
            count += 1
        say(f"q={q}: {windows} positive even deletion counts; exact gapless deficit range [{q-2},{end}].")
    say(f"All {count} explicit graphs for q=64,67 passed, including all end cases above.")
    for q in (71,81,97,101,121,125,128):
        high = q-2
        for lo,hi,t,k,a,b in intervals(q):
            check(lo <= high+1 and hi-lo == t*(b-a), ("window",q,k,lo,hi,high))
            high = max(high,hi)
        check(high*200 >= q**3,("length",q,high))
    say("Additional exact checks of every interval for q=71,81,97,101,121,125,128.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    test_base()
    test_groups()
    test_deletions()
    say("PASS. Explicit graph checks test all pairs independently of the proof; they do not establish the infinite result.")
    if args.record:
        (Path(__file__).resolve().parents[1]/"verification"/"poles.txt").write_text(
            "\n".join(report)+"\n",encoding="utf-8")
