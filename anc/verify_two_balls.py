"""Integer checks for the two-ball example and the elementary entropy estimates."""
from math import comb


def volume(n, s):
    if s < 0:
        return 0
    if 2*s > n:
        return (1 << n) - volume(n, n-s-1)
    layer = total = 1
    for j in range(s):
        layer = layer * (n-j) // (j+1)
        total += layer
    return total


def check():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    # h(i/100) is (log_2(P/Q))/100.
    for i, lo, hi in ((11,4999,5000), (22,7600,7605)):
        P, Q = 100**100, i**i * (100-i)**(100-i)
        assert (Q**100 << lo) < P**100 < (Q**100 << hi)
    assert 3**9 > 2**14
    n, m, s, r = 65536, 16, 32233, 33
    assert 2*s > n//2 and n > s >= r >= m
    a = volume(n,s)+volume(n+m,r)-volume(n,r)
    assert (1 << (n-m-1)) < a < (1 << (n-m))
    assert n+m-(a.bit_length()-1) == r
    # Equation for the fibers over labels of weights 1,...,m.
    u = s+r-m
    v = volume(n,u)
    term = comb(n,u)
    total = volume(n,2*s)
    for j in range(m,0,-1):
        total += comb(m,j)*v
        term = term*(n-u)//(u+1)
        v += term
        u += 1
    assert v == volume(n,s+r)
    assert a < total and total**9 < (a**9 << 160)
    print("Two balls in dimension",n+m,"require",1 << r,"cosets.")
    print("Exact integer comparison N > 2 K^(9/5) verified.")


if __name__ == "__main__":
    check()
