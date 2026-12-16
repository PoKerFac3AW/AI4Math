#!/usr/bin/env python3
"""Exact numeric prototype for the P411 3/5 residual check. One real group only."""
from pathlib import Path
from math import gcd, isqrt
import hashlib
import json
import re
import sys

DIR = Path.home() / "Documents/ChatGPT/AI4Math/work/BlueTriangleNew"
INPUT = DIR / "P411-scan2-C-self-contained-312209-312349-v2-20261215.lean"
INPUT_SHA = "195f350dfe2b9b3f6d30aeb084cd424246cfd45fa9eb4efa211a6488f647ca6a"
VETO5 = {1: (0,1,3), 2: (0,1,2,4), 3: (0,2,3,4), 4: (0,2,3)}
PRIME = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83)
SQUARES = {p: {j*j % p for j in range(p//2+1)} for p in PRIME}

def raw_veto(p, P, T):
    return P % p == 0 or (T % 2 == 1 if p == 2 else
                           (T*T - 4*P) % p not in SQUARES[p])

def classes(F, d, P0, T0):
    """Survivor representatives modulo 15 without enumerating [1, hi]."""
    assert F % 3 == 0 and d % 3 != 0 and P0 % 3 != 0
    p3, t3, dt3 = P0 % 3, T0 % 3, (4*d) % 3
    allow3 = [j for j in range(3) if ((t3 + dt3*j)**2 - p3) % 3 in (0,1)]
    f5, p5 = F % 5, P0 % 5
    inv_step = pow(4*f5, -1, 5)
    allow5 = [((p - p5)*inv_step) % 5 for p in range(5) if p not in VETO5[f5]]
    rs = [(10*a+6*b) % 15 for a in allow3 for b in allow5]
    assert len(rs) == len(set(rs)) <= 4
    return rs

def rjs(hi, rs):
    assert 0 <= hi < 30
    hits = [J for J in rs + [w+15 for w in rs] if 1<=J<=hi]
    assert len(hits) == len(set(hits))
    return hits

def list_bytes(xs, to_str=lambda x: hex(x) if x>=10 else str(x)):
    return len(("[" + ",".join(map(to_str, xs)) + "]").encode())

def run():
    raw = INPUT.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == INPUT_SHA
    src = raw.decode()
    t, g = 312209, 8
    row = re.search(rf"^theorem top{t} : pmScan2Top {t} = (\d+)", src,re.M)
    top = int(row[1])
    spl = lambda txt: [int(x,0) for x in txt.split(",") if x]
    original = spl(re.search(rf"^def a{t}_{g} : List ℕ := \[([^\n]*)\]",src,re.M)[1])
    blocks = [spl(re.search(rf"^def pmScanUBlock{i} : List ℕ := \[([^\n]*)\]",src,re.M)[1])
              for i in range(3*g,3*g+3)]
    us = [u for block in blocks for u in block
          if t<u<=top and not(375336<=u<=381049 or 381774<=u<=401602)]
    assert len(us)==len(original)>0
    saved = []; logs = []; total=remain=active=0; maxct=0
    for u,val in zip(us,original):
        F = 1692576*(t-1)*(u-1)
        G = 1692565*t*u
        d = max(F-G,0)
        H = 2*F//d if d else 0
        s0 = isqrt(H*(H+1)//(4*d)) if d else 0
        X = max(u,F//d if d else 0)+1+(s0+1)
        real_gate = d>0 and X<=H and 4*F*(d*X-F)<X*(F*(X-1)+1) and gcd(G,4*F)==1
        if val%2==0:
            assert not real_gate and val//2==s0
            saved.append(val); logs.append([u,None]); continue
        active+=1
        assert real_gate
        b = val//2
        r = b % 2**60
        qbits = b//2**60
        s = qbits%128
        hi = qbits//128%32
        pack = qbits//4096
        assert s==s0 and hi <= s and hi < 30 and (G*r+1)%(4*F)==0
        assert X*(X+1)<=r+4*F
        T0=(d*r+F-1)//F
        qc=(G*r+1)//(4*F)
        assert T0+4*qc==r+1 and (F*(T0-r-1)+1)%5==0 and F%5!=0 and G%5==0
        rs=classes(F,d,r,T0)
        maxct=max(maxct,len(rs))
        Js=rjs(hi,rs)
        direct=[J for J in range(1,hi+1)
                if not raw_veto(3,r+4*F*J,T0+4*d*J)
                and not raw_veto(5,r+4*F*J,T0+4*d*J)]
        assert sorted(Js)==direct
        total+=hi; remain+=len(Js)
        jpack=0
        for k,J in enumerate(Js):
            ix=(pack>>(5*(J-1)))&31
            assert 2<ix<len(PRIME) and raw_veto(PRIME[ix],r+4*F*J,T0+4*d*J)
            jpack|=ix<<(5*k)
        saved.append(1+2*(r+2**60*(s+128*(hi+32*jpack))))
        logs.append([u,rs,Js])
    new_bytes=list_bytes(saved); old_bytes=list_bytes(original)
    assert total>remain>0 and new_bytes<old_bytes
    stats=dict(t=t, group=g, u_range=[min(us),max(us)], candidates=len(us), active=active,
               raw_checks=total, residual_checks=remain, skipped=total-remain,
               old_word_literal_utf8=old_bytes, new_word_literal_utf8=new_bytes, max_residue_classes=maxct)
    return dict(stats=stats, original=original, reduced=saved, records=logs, original_source_sha256=INPUT_SHA)

if __name__ == "__main__":
    result=run()
    print(json.dumps(result['stats']))
    if len(sys.argv)==2 and sys.argv[1]=="save":
        path=DIR/"P411-Table1-Residual-CRT-3-5-OneGroup-Audit-20261215.json"
        payload=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
        try:
            with path.open("xb") as f:f.write(payload)
        except FileExistsError:
            assert path.read_bytes()==payload
        print("numeric_artifact_SHA256", hashlib.sha256(payload).hexdigest())
