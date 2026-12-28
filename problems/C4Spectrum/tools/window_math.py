"""Compact edge counts in a rectangular deletion schedule over F_q.

Only the final b columns (b = 2 or 3) can be modified. Field elements are
encoded as base-p integers, constant coefficient first. No q-by-q table is
allocated and no list of deleted points is needed to count induced edges.
"""
from functools import lru_cache
from poles import decompose, irreducible, rem
from spectrum import check


@lru_cache(None)
def field(q):
    return Field(q)


class Field:
    def __init__(self,q):
        self.q = q
        self.p,self.e = decompose(q)
        self.modulus = irreducible(self.p,self.e) if self.e > 1 else None

    def digits(self,x):
        for _ in range(self.e):
            yield x % self.p
            x //= self.p

    def encode(self,vec):
        return sum((v % self.p)*self.p**i for i,v in enumerate(vec))

    def sub(self,x,y):
        if self.e == 1:
            return (x-y) % self.p
        return self.encode(a-b for a,b in zip(self.digits(x),self.digits(y)))

    def mul(self,x,y):
        if self.e == 1:
            return x*y % self.p
        a = [0]*(2*self.e-1)
        for i,u in enumerate(self.digits(x)):
            for j,v in enumerate(self.digits(y)):
                a[i+j] += u*v
        return self.encode(rem(a,self.modulus,self.p))

    def pairs(self,x,y,w):
        """Count 0 <= u < x, 0 <= v < y with u+v=w, without digit carries."""
        # Split at the leading digit. Full blocks contribute their common
        # length per matching pair of digits. Recurse on at most one pair
        # of partial blocks.
        check(0 <= x <= self.q and 0 <= y <= self.q and 0 <= w < self.q,"prefix")
        count, size, p = 0, self.q, self.p
        while x and y:
            if x == size or y == size:
                return count + min(x,y)
            size //= p
            a,r = divmod(x,size)
            b,s = divmod(y,size)
            c,w = divmod(w,size)
            both = sum(max(0,min(a-1,z)-max(0,z-b+1)+1) for z in (c,c+p))
            count += both*size
            if (c-a)%p < b:
                count += r
            if (c-b)%p < a:
                count += s
            if (a+b)%p != c:
                break
            x,y = r,s
        return count


def peak(q,s):
    return q*s*s-(q+1)*s-q


def foot(q,s,b,t):
    return peak(q,s)-q+2-(2*s-b-1)*b*t


def start(q):
    return (q+18)//2


def entry(q):
    return foot(q,start(q),3,(q-1)//2)


class Rectangle:
    """C = [0,s), F = [2,s-b), B = [s-b,s), T = first t allowed rows."""
    def __init__(self,q,s,b,t):
        self.q,self.s,self.b,self.t = q,s,b,t
        self.K = field(q)
        self.B = range(s-b,s)
        self.bad = {0}
        if q%2:
            half = (self.K.p+1)//2
            check(half < s,("missing half",q,s))
            self.bad.update(self.K.mul(half,self.K.mul(a,a)) for a in self.B)
        check(2*t < q and t+2 <= s-b-2 and 1 <= b <= s-2 and s <= q,
              ("rectangle",q,s,b,t))
        check(2*(s-b-2) >= q+7 or (q,s-b) == (23,16),("cover",q,s,b))
        check(self.limit(t) <= q,"not enough rows")
        self.loops = s if q%2 else q

    def limit(self,k):
        """The first k allowed rows equal [0,limit(k)) minus the bad rows."""
        for v in sorted(self.bad):
            if v < k:
                k += 1
        return k

    def prefixes(self,d):
        check(0 <= d <= self.b*self.t,"hole count")
        return {a:self.limit(max(0,min(self.t,d-i*self.t))) for i,a in enumerate(self.B)}

    def deleted(self,d):
        for a,x in self.prefixes(d).items():
            for u in range(x):
                if u not in self.bad:
                    yield a,u

    def arcs(self,d):
        """Exactly twice the number of internal edges of the first d holes."""
        cols = self.prefixes(d)
        count = 0
        for a,x in cols.items():
            for b,y in cols.items():
                w = self.K.mul(a,b)
                count += self.K.pairs(x,y,w)
                for u in self.bad:
                    v = self.K.sub(w,u)
                    if u < x and v < y:
                        count -= 1
                    if u < y and v < x and v not in self.bad:
                        count -= 1
        check(0 <= count <= self.b*d and count%2 == 0,("induced",count,d))
        return count

    def spare(self,n,d):
        return n+d-self.s*(self.q+1)-2

    def level(self,n,d):
        return (peak(self.q,self.s)+self.q-self.loops+1+self.spare(n,d)%2
                -(2*self.s-1)*d+self.arcs(d))

    def pick(self,n,m):
        """Binary search for the number of holes, then solve for k exactly."""
        target = 2*m-3*(n-1)
        left,right = max(0,-self.spare(n,0)),self.b*self.t
        if left > right or target >= self.level(n,left):
            return None
        # As d increases the level falls by at most 2s and by at least
        # 2s-2-2b. Compare the bottom of each parity window with the target.
        while left < right:
            mid = (left+right)//2
            if self.level(n,mid) <= target+2*self.q:
                right = mid
            else:
                left = mid+1
        delta = self.level(n,left)-target
        if delta > 2*self.q:
            return None
        check(2 <= delta and delta%2 == 0,(n,m,delta))
        pairs,cap = divmod(self.spare(n,left),2)
        return dict(family="frame",n=n,m=m,q=self.q,s=self.s,b=self.b,t=self.t,
                    deleted=left,induced=self.arcs(left)//2,k=delta//2,cap=cap,pad=pairs)
