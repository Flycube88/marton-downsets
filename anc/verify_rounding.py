"""Exact checks for the binary rounding lemma. Pure Python, integer arithmetic.

All p,s,delta grid points have denominator T. Entropy arguments have
denominator T*T, entropy bounds denominator R. Only the leaves certify
inequalities. The choices of subdivision and trial delta have no other role.
"""
from functools import lru_cache

T = 1 << 80
D = T*T
assert D == 1 << 160
R = 1 << 144


def ln_lower(n, d):
    """d <= n <= 2d.  Return w with w <= R ln(n/d) <= w+256."""
    assert d <= n <= 2*d
    z = (R*(n-d))//(n+d)
    z2 = z*z//R
    power = z
    total = 0
    for j in range(1, 100, 2):
        total += power//j
        power = (power*z2)//R
    return 2*total


LN2 = ln_lower(2, 1)
assert 1000*(LN2+256) < 694*R and 1000*LN2 > 693*R


@lru_cache(None)
def log_bounds(n):
    """Bounds for R log_2(n/D), n positive."""
    assert 0 < n <= D
    e = n.bit_length()-1
    s = R*(e-160)
    w = ln_lower(n, 1 << e)
    return s+R*w//(LN2+256), s+R*(w+256)//LN2+1


@lru_cache(None)
def entropy(n):
    """Bounds for R h(n/D)."""
    assert 0 <= n <= D
    if n == 0 or n == D:
        return (0, 0)
    l, u = log_bounds(n)
    a, b = log_bounds(D-n)
    return (-(n*u+(D-n)*b))//D, (-(n*l+(D-n)*a))//D+1


@lru_cache(None)
def bounds(a, b):
    """h, F=1-h lower bounds scaled by R, v upper bound scaled by R^2."""
    assert 0 < a < b <= T//2
    h, _ = entropy(a*T)
    _, k = entropy(b*T)
    f = R-k
    m, _ = entropy(2*a*(T-a))
    n, _ = entropy(2*b*(T-b))
    v = min((2*k-n)*R - h*h, (R-m)*R-f*f, 39*(R-h)**2//100+1)
    assert h > 0 and f > 0 and v > 0
    return h, f, v


def scalar(a, b):
    h, f, v = bounds(a, b)
    if 50*v <= 11*h*f and 5*v*R <= 2*h*f*f:
        return 1
    c = (a+b)//2
    assert a < c < b
    return scalar(a, c)+scalar(c, b)


def rough(n):
    """Integer heuristic for choosing the witness, irrelevant to validation."""
    e = n.bit_length()-1
    w = 1 << e
    z = ((n-w) << 18)//(n+w)
    return e*(1 << 18) + (z*(15*(1 << 36)+5*(z*z)+3*(z**4 >> 36))*2)//(15*47632711549)


def trial(a, b, u, v):
    lo = 0
    hi = min((a*T)//v, ((T//2-b)*T)//(T-u))
    for _ in range(17):
        m = (lo+hi)//2
        x = b*T+(T-u)*m
        y = a*T-v*m
        if (27*T+23*v)*(rough(D-x)-rough(x)) >= 23*v*(rough(D-y)-rough(y)):
            lo = m
        else:
            hi = m
    return lo


def certifies(a, b, u, v, delta):
    """A direct integer sufficient condition on [a,b] x [u,v], scaled by T."""
    assert 0 <= u < v <= T and delta > 0
    x = b*T+(T-u)*delta
    y = a*T-v*delta
    assert 0 <= y < a*T < b*T < x <= D//2
    h, f, w = bounds(a, b)
    # Integral lower bound A_0=(h(x)-h(b))/(1-u)
    # and upper bound B_0=(h(a)-h(y))/v, each scaled by R.
    A = (entropy(x)[0]-entropy(b*T)[1])*T//(T-u)
    B = (entropy(a*T)[1]-entropy(y)[0])*T//v+1
    coeff = (9*T-5*v)*(T-v)*h + (11*T+5*u)*u*f
    gain = (27*T+23*v)*A-23*v*B
    return coeff*gain >= 1000*T**3*w


def rectangle(a, b, u, v):
    t = trial(a, b, u, v)
    if t and certifies(a, b, u, v, t):
        return 1
    if (b-a)*min(T, b+v, T//2-b+T-u) > (v-u)*min(b, T//2-a):
        c = (a+b)//2
        assert a < c < b
        return rectangle(a, c, u, v)+rectangle(c, b, u, v)
    c = (u+v)//2
    assert u < c < v
    return rectangle(a, b, u, c)+rectangle(a, b, c, v)


def check():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    pieces = boxes = 0
    last = 15*T//32
    for i in range(2, 33):
        a, b = T >> i, min(15*T//32, T >> (i-1))
        assert b == last
        pieces += scalar(a, b)
        boxes += rectangle(a, b, 0, T)
        last = a
    assert last == (T >> 32)
    assert pieces == 855 and boxes == 21245
    for j in range(1, 17):
        b = 1 << (j+1)
        assert 1000*99*54*(5*j+4)*(54*b+44*32) > 2001*100*100*5*100*b
    print("Verified binary rounding on [2^-32,15/32] x [0,1].")
    print("Scalar intervals", pieces, "rectangles", boxes)


if __name__ == "__main__":
    check()
