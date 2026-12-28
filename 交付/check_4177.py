"""Verify a concrete split at every gain in [24,108], using byte-packed walk counts."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent / "problems/C4Spectrum/tools"
sys.path.insert(0, str(TOOLS))
from triples import make, plan  # Only the generator. No calls to Graph.audit.

Q, H, N, E = 64, 16, 4177, 135200
OLD = Q*(Q+1)
ONE = int.from_bytes(b"\x01"*N, "little")
LOW, HIGH = ONE*127, ONE*128


def need(test, message):
    if not test:
        raise ValueError(message)


def times(x, y):
    # GF(64) in the chosen labelling, with X^6 = X^5 + 1.
    out = 0
    while y:
        if y % 2:
            out ^= x
        x = (x << 1) ^ (0b1100001 if x & 32 else 0)
        y >>= 1
    return out


def old_plane():
    field = range(Q)
    table = [[times(a,b) for b in field] for a in field]
    for a in range(1,Q):
        need(set(table[a]) == set(field), "invalid multiplication table")
    expected = []
    for a in field:
        for u in field:
            neighbors = {Q*b + (table[a][b] ^ u) for b in field}
            neighbors.discard(Q*a+u)
            neighbors.add(Q**2+a)
            expected.append(neighbors)
    for a in field:
        expected.append(set(range(Q*a,Q*(a+1))))
    need(len(expected)==OLD and sum(map(len,expected))==2*(E-Q), "old plane size")
    return expected


def check_graph(adj, total, expected, certificate):
    need(len(adj)==N and sum(map(len,adj))==2*total, ("order or size",total))
    degree = max(map(len,adj))
    need(degree < 128, "walk counter would overflow")
    rows = []
    for i, neighbors in enumerate(adj):
        need(i not in neighbors and all(0 <= j < N and i in adj[j] for j in neighbors),
             ("simple undirected graph",total,i))
        if i < Q**2:
            need(neighbors == expected[i], ("changed affine adjacency",total,i))
        elif i < OLD:
            need({j for j in neighbors if j<OLD} == expected[i], ("changed pole",total,i))
        # Encode one matrix row with a byte for each column.
        row = bytearray(N)
        for j in neighbors:
            row[j] = 1
        certificate.update(row)
        rows.append(int.from_bytes(row,"little"))
    square = []
    for i, neighbors in enumerate(adj):
        # Each entry of A^2 is at most degree < 128, so addition is exact byte by byte.
        row = sum(rows[j] for j in neighbors)
        off_diagonal = row - (len(neighbors) << (8*i))
        need((off_diagonal & (254*ONE)) == 0, ("two common neighbors",total,i))
        square.append(row)
    for i, neighbors in enumerate(adj):
        # After the preceding test every off-diagonal entry is 0 or 1.
        # Hence each entry of A^3 is at most 2*degree < 256.
        row = sum(square[j] for j in neighbors)
        # An entry is positive iff its high bit is on or the low seven bits plus
        # 127 turn that bit on. The masked addition cannot carry to the next byte.
        positive = (row | ((row & LOW) + LOW)) & HIGH
        exempt = (rows[i] << 7) | (128 << (8*i))
        need((positive | exempt) == HIGH, ("unsaturated nonedge",total,i))


def main():
    expected = old_plane()
    cert = sha256()
    pairs = nonedges = 0
    lo,hi = (3*H+1)//2, min((H+1)**2//2, ((H+1)**2+H+1+2*Q)//4)
    need((lo,hi)==(24,108), "endpoints")
    for gain in range(lo,hi+1):
        spec = plan(Q,H,gain)
        g,_ = make(spec)
        check_graph(g.adj,E+gain,expected,cert)
        if gain == lo:
            # The low endpoint has eight matched pairs of leaves.
            for a,b,delta,reason in ((OLD+1,OLD+2,-1,"unsaturated nonedge"),
                                     (OLD+1,OLD+3,1,"two common neighbors")):
                bad = [row.copy() for row in g.adj]
                for u,v in ((a,b),(b,a)):
                    (bad[u].add if delta==1 else bad[u].remove)(v)
                try:
                    check_graph(bad,E+gain+delta,expected,sha256())
                except ValueError as error:
                    need(reason in str(error),("wrong rejection",error))
                else:
                    raise ValueError("negative control accepted")
        pairs += N*(N-1)//2
        nonedges += N*(N-1)//2-(E+gain)
        if (gain-lo+1)%10==0:
            print(f"Completed {gain-lo+1} of {hi-lo+1} graphs.",flush=True)
    need((pairs,nonedges)==(741333960,729836350), "incorrect totals")
    lines = ["对 4177 点替换类每个边数的独立复核", "",
             "固定 q=64，h=16。使用 triples.plan 和 triples.make 生成图，未调用 Graph.audit。",
             "对照 GF(64) 的二进制多项式乘法检查所有旧边和新旧点之间允许的接边。",
             "逐字节精确计算邻接矩阵的平方和立方，核对非对角公共邻点数和每条缺边的三边路。",
             f"边数从 {E+lo} 至 {E+hi}，共 {hi-lo+1} 张图，每个边数取一张。",
             f"共核对 {pairs:,} 个无序点对，其中 {nonedges:,} 个是非边。各张图中的点对分别计数。",
             "全部邻接矩阵按边数升序、行优先、每项一字节拼接。",
             f"SHA-256 {cert.hexdigest()}",
             "负对照通过。删去一条匹配边被判为不饱和，增加一条跨匹配边被判为出现四环。",
             "有限检查只覆盖各边数的一张图。每个边数的存在性和上下界另有一般 Lean 证明。",
             "PASS."]
    result = "\n".join(lines)+"\n"
    print(result,end="")
    need(result == (HERE/"4177点复核.txt").read_text(encoding="utf-8"), "reference output mismatch")


if __name__=="__main__":
    main()
