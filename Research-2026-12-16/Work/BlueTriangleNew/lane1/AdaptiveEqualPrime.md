# Equal primes on the adaptive long-prime bridge

In AdaptivePrimeBridge (1) one may impose p != p' on T_de without
changing the local prediction or stated error. More precisely the
removed terms contribute
 O( K log K / M + sqrt(K) M^(3/2) log^3 K )
under ordinary RH. This is a fixed-K signed estimate. The proof below
even permits an arbitrary bounded multiplier depending only on d,e.

Set t=d+e<2D and v=tp/K. For each pair the sum is
 sum_{p>P} log^2 p W(tp/K) B_de(tp/K),
 B_de(v)=b(dv/t)b(ev/t).
The B_de are uniformly smooth with support in a fixed compact subset
of (0,2), including when one of the factors vanishes identically.
The prime theta estimate on RH and partial summation replace the sum by
 (K/t) integral_{v>t/D} log(Kv/t) W(v) B_de(v) dv
at cost O(sqrt(K/t) log^3 K): the sharp endpoint and W have bounded
variation and bounded sup uniformly. With fewer than t pairs per t,
the aggregate error is O(sqrt(K) M^(3/2) log^3 K).

The unrestricted integral without K/t is O_A(log K M^-A) for every
fixed A by integration by parts against the frequencies of W. For
t<D subtract the lower omitted tail from this integral; for t>=D
use the upper tail directly. Both tails are bounded by
 O_A((log K)/M (1+M |t/D-1|)^(-A))
by Schwartz decay. Since D=CM with C fixed, the sum of these decays
over integer t is O_C(1) for A>1. Multiplying by K/t and summing over
the fewer than t pairs gives the claim. This does not remove d=e
with distinct primes, or estimate the other signed discrepancies.
