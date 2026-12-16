"""Exact finite checks for common grids, integer shifts and real-window overlap."""
from fractions import Fraction as F
from functools import lru_cache
def sgn(n):return (n>0)-(n<0)
trials=0;windows=0
for N in (12,25,47,72):
 def f(i):return ((i*i+7*i+3)%17-9) if i>0 else 0
 def g(i):return f(N-i)
 def mass(d,I):return sum(d(i) for i in I)
 def D(m):return sum(f(i)*f(m-i) for i in range(1,m))
 def P(L):return sum(D(m)*sgn(N-m)*max(0,1-F(abs(N-m),L)) for m in range(1,int(N+2*L+1)))
 def blocks(t,L):return [range(t+j*L+1,t+(j+1)*L+1) for j in range(-6-t//L,N//L+7-t//L) if t+(j+1)*L>=-3*L and t+j*L+1<=N+3*L]
 def Q(t,L):return sum(f(x)*g(y)-f(y)*g(x) for I in blocks(t,L) for x in I for y in I if x<y)
 def det(A,B):return mass(f,A)*mass(g,B)-mass(f,B)*mass(g,A)
 def cert(t,L):return F(sum(mass(z,J)**2 for I in blocks(t,L) for d in range(1,L) for J in (I[:d],I[d:]) for z in (f,g)),L)
 for H in (2,4,8,16):
    for L in (1,2,4,8,16):
        if L>H:continue
        assert F(sum(Q(t,L) for t in range(H)),H)==P(L)
    for t in range(H):
        for a in (1,2,4,8):
            if a>=H:continue
            G=sum(det(I[:L//2],I[L//2:]) for L in (2,4,8,16) if a<L<=H for I in blocks(t,L))
            assert G==Q(t,H)-Q(t,a)
            assert abs(G-P(H)+P(a))<=cert(t,H)+cert(t,a)
            assert abs(Q(t,H)-P(H))<=cert(t,H)
            trials+=1
 for h in [F(1),F(3,2),F(13,4),F(7)]:
    q=h.denominator
    def B(x,y):return sum(f(n) for n in range(int(x//1)+1,int((x+y)//1)+1))
    xs=[F(2*j+1,2*q) for j in range(-int(2*h*q),q*N+int(2*h*q))]
    a=sum(B(x,h)*(B(N-2*h-x,h)-B(N-x,h)) for x in xs)/q
    b=sum((B(x,h)-B(x+h,h))*B(N-2*h-x,2*h) for x in xs)/q
    assert a==b==2*h*(P(2*h)-P(h))
    windows+=1
print(trials,'common-origin telescope, endpoint certificates and expectation checks passed')
print(windows,'real-window reflected Haar versus parent exact integral checks passed')
