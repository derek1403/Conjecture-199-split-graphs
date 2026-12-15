"""Independent arithmetic checks for split.tex. Standard Python, no packages.
Run with py verify.py. No claims about formal verification of graph lemmas.
"""
from itertools import product

def identities():
    # Both sides are polynomials of individual degree at most 3 in the
    # five variables on each branch. Check a Cartesian interpolation grid.
    for c,s,b,j,q in product(range(1,5), repeat=5):
        k,m,p=2*c+b+s,2*c+b,c+j
        a,e,D=k-2*c,k-p,k+c*s
        w=e-p
        for L,M in ((0,c),(c-s-1,s+1)):
            assert 2*m*c*(k-c)-2*L*D-c*k*(k-1)==c*k*(b-s-1)+2*D*M
            cross=(m-q)*(4*c*(k-c)-w*w)-4*L*D-8*c*e*(p-q)
            for h in (0,1):
                r,n=s+2-h,p-q+2-h
                t=m-q-2*n
                assert e==n+t+r
                assert cross==2*c*k*(t-s+2-2*h)+4*D*M+4*c*j*(k-2*q)+2*c*a*q+(q-b)*w*w
                cap=(c+1)*(k-2*r)+2*n-c*(m-t)
                assert cap==4*c+2*b-s-q-t-4+2*h-c*(s+4-2*h-t)
                assert cap+(2*r-c)*t==2*b-s-q-4+2*h+(2*r-1)*t-c*(s-2*h)
    for p,e,x,y in product(range(1,5), repeat=4):
        d,w=x+y,e-p
        assert 8*(e*x+p*y-2*x*y)==4*d*(p+e-d)-w*w+(2*x-2*y+w)**2

def survivors(c):
    """Enumerate the tuples in Computational Fact 3, Section 5 of split.tex."""
    for k in range(2*c + 1, 4*c - 4):        # (1) range
        for m in range(c + 2, k):
            s = k - m
            L = max(0, c - s - 1)
            D = k + c*s
            if 2*m*c*(k-c) - 2*L*D > c*k*(k-1):  # (6) plot
                continue
            for h in (0, 1):
                r = s + 2 - h
                for p in range(c, k):           # N(x) in B, A nonempty
                    e = k - p
                    w = e - p
                    # Strict Hall and (2) counts, with t nonnegative.
                    for q in range(max(1, 2*p + 4 - 2*h - m), p):
                        n = p - q + 2 - h
                        t = m - q - 2*n
                        if h == 1 and p == c and t < r:   # (5) special
                            continue
                        capacity = (c+1)*(k - 2*r) + 2*n
                        if capacity < c*(m-t):            # (3) cap
                            continue
                        if capacity + 2*r*t < c*m:        # (4) all
                            continue
                        # (8) rows multiplied by p > 0. No use of 2q <= k.
                        if p*c*m > p*((c+1)*p + e) + 2*c*e*(p-q):
                            continue
                        if (m-q)*(4*c*(k-c) - w*w) > 4*L*D + 8*c*e*(p-q):  # (7) cross
                            continue
                        yield c, k, m, h, p, q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    identities()
    print("Polynomial identities passed")
    for c in range(3, 12):
        candidates = list(survivors(c))
        print(f"c={c:2d}  survivors={len(candidates)}")
        if candidates:
            raise RuntimeError(candidates)

