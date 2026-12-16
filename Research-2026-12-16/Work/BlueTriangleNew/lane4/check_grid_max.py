"""Finite checks of grid cell length, coverage and the centered maximal transfer."""
from fractions import Fraction as F
from math import ceil
cases=0
for X in (256,455,1024):
    a=[(i*i+17*i+9)%71 for i in range(3*X+1)]
    p=[0]
    for z in a:p.append(p[-1]+z)
    def total(l,r):return p[r+1]-p[l]
    for D in (4,8,12,16,24,36,64):
        if D>X//16:continue
        for r in (0,1,D//2,D-1):
            cover=set()
            for m in range(ceil(X/2),5*X//2+1):
                if m%D!=r:continue
                cell=range(m-D//2,m+D//2)
                assert len(cell)==D
                assert not cover.intersection(cell)
                cover.update(cell)
                for x in cell:
                    assert x-2*D<=m-D<=m+D<=x+2*D
                    assert F(total(m-D,m+D),2*D+1)<=2*F(total(x-2*D,x+2*D),4*D+1)
                    cases+=1
            assert set(range(X,2*X+1))<=cover
print(cases,'disjoint cell, whole-cell local average and coverage checks passed')
