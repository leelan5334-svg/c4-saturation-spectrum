"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

def primepow(n):
    p=next((i for i in range(2,isqrt(n)+1) if n%i==0),n)
    while n%p==0:n//=p
    return n==1
n=3393
q=max(i for i in range(2,isqrt(n)+1) if primepow(i))
assert (q,(3*n-5)//2,(3*(n-1)+q**3-3*q**2-2*q+4)//2)==(53,5087,75262)
q,h=64,16
r=h+1
v=q*q+q+1+h
e=q*(q+1)**2//2
assert q>=r*(r+5)//6
assert (v,(3*v-5)//2,e+ceil(3*h/2),e+min(r*r//2,(r*r+r+2*q)//4))==(4177,6263,135224,135308)
print('边数谱   3393 点公式端点为 5087 和 75262。4177 点替换类的端点为 135224 和 135308。')
