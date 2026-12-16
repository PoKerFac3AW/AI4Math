"""Diagnostic only. Local, non-exhaustive window of Odlyzko's tabulated zeros."""
from urllib.request import Request, urlopen
import cmath, hashlib, math, re, statistics
from collections import defaultdict

URL = "https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros3"
BASE = 267653395647
raw = urlopen(Request(URL, headers={"User-Agent":"Goldbach research reproducibility"}), timeout=20).read()
offsets = [float(x) for line in raw.decode("ascii").splitlines()
           if (x:=line.strip()) and re.fullmatch(r"[0-9]+\.[0-9]+", x)]
assert len(offsets)==10000 and all(b>a for a,b in zip(offsets,offsets[1:]))
assert abs(offsets[0]-1.8475231278)<1e-8
V=2**((BASE+int(offsets[0])).bit_length()-1)
ell=math.log(2*V); near=1/math.log(4*math.pi*V)
order=math.ceil(4*math.log(2*ell))
bins=defaultdict(list)
for i,x in enumerate(offsets):
    j=math.floor(x)
    bins[j].append((i,x-j-.5))
# Subtract a common phase at BASE; all quantities below use phase differences.
const=1+math.log(2*math.pi)-math.log(BASE/V)
q=[x*const-(BASE+x)*math.log1p(x/BASE) for x in offsets]
pair_weights=[]
for i,x in enumerate(offsets):
    k=i+1
    while k<len(offsets) and offsets[k]-x<1:
        d=offsets[k]-x
        pair_weights.append((i,k,d))
        k+=1
diag=sum(sum(r**(2*k)/math.factorial(k) for k in range(order+1))
         for b in bins.values() for _,r in b)
rows=[]
for exponent in (4.10,4.25,4.40,4.55,4.70,4.85):
    for j in range(8):
        w=exponent*math.log(V)+j/8
        phases=[cmath.exp(1j*(qi-x*w)) for qi,x in zip(q,offsets)]
        moment=sum(sum(abs(sum(phases[i]*r**k for i,r in b))**2/math.factorial(k)
                       for k in range(order+1)) for b in bins.values())
        vals=[]
        for m in (1,2,4,8):
            vals.append(2*sum((1-m*d)*(phases[i]*phases[k].conjugate()).real
                       for i,k,d in pair_weights if near<d<1/m)/len(offsets))
        rows.append((moment/diag,*vals))
print("Source:",URL)
print("Source SHA256:",hashlib.sha256(raw).hexdigest())
print("Zeros:",len(offsets),"tabulated around",BASE,"height; dyadic V:",V)
print("48 deterministic log N probes, N approximately V^a, 4.10<=a<=4.85,")
print("a local portion of one height shell only. No statistical sampling claim.")
for col,name in enumerate(("phase moments / exact diagonal",
                           "signed intermediate Fejer m=1 / zero",
                           "signed intermediate Fejer m=2 / zero",
                           "signed intermediate Fejer m=4 / zero",
                           "signed intermediate Fejer m=8 / zero")):
    values=[row[col] for row in rows]
    print("%s: min %.5f / median %.5f / max %.5f" %
          (name,min(values),statistics.median(values),max(values)))
print("This is an empirical diagnostic, not a uniform bound, certificate,")
print("or evaluation of the full signed entropy sum.")
