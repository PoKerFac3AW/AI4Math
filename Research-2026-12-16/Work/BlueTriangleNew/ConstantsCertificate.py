"""Integer-only enclosures for an explicit Rankin/Selberg fallback constant."""
Q = 10**24

def ex(num, den):
    """Bounds Q*e**(num/den), 0<=num/den<=4."""
    assert 0 <= num <= 4*den
    lo = hi = a = b = Q
    for j in range(1, 41):
        a = a*num//(den*j)
        b = (b*num+den*j-1)//(den*j)
        lo += a
        hi += b
    # Starting with term 41, each successive ratio is at most 4/41.
    # Tail after term 40 is at most (4/37)*term40 < term40/8.
    return lo, hi+(b+7)//8

def inv(bounds):
    lo, hi = bounds
    return Q*Q//hi, (Q*Q+lo-1)//lo

def certified(c, gn, gd, M):
    p_lo,p_hi = ex(c*gn,gd)
    c_lo,c_hi = inv(ex(c,1))
    rank_hi = (p_hi*Q+Q-c_hi-1)//(Q-c_hi)
    saved_lo = 0
    def term(j):
        vl,vh = inv(ex(c*(M-j),M))
        return vl*(p_lo-vh)//Q
    for k in range(1,M):
        _,e_hi = inv(ex(c*k,M))
        t = (Q-e_hi)**2//Q
        t = t*min(term(k),term(k+1))//Q
        t = t*Q//(Q-c_lo)
        t = t*Q//(Q-c_lo)
        saved_lo += t//(k+1)
    return rank_hi-saved_lo

u = certified(3,47,1000,80)
assert u*100 < 99*Q
print(f'All-integer upper bound on the limiting coefficient: {u}/{Q} < 0.99')

