#!/usr/bin/env python3
"""Extract the small-grid certificates from the Lean proof.

usage: extract_small.py PROOF.lean OUT.json

The Lean proof (namespace GridPrimeT4) stores, for every m, a bit mask of the
n for which the search of rule 1 is replayed and a packed table of
certificates for the remaining n.  This script replays the decision procedure
of the Lean file only as far as needed to unpack these tables, and writes

  * the certificate (rule, transposed?, parameters) of every pair (m, n) with
    3 <= m <= n, mn < 25000 that the Lean proof does not settle by rule 1
    applied to (m, n) itself;
  * the 37 explicit paths and the 2 explicit labelings.

The output is checked, independently of Lean, by checkers/check_small.py.
The rule numbers are those of Proposition 4.6 of the paper; the Lean file
stores rule 5 with w = 1 separately (tag 7), which is merged here.
"""
import json
import re
import sys
from math import gcd

if not __debug__:
    sys.exit('Do not run this script with the option -O.')

src = open(sys.argv[1], encoding='utf-8').read()
t4 = src[src.index('namespace GridPrimeT4'):src.index('end GridPrimeT4')]

def table(name, nxt):
    seg = t4[t4.index('def ' + name + ':'):t4.index(nxt)]
    return {int(a): int(b, 16) for a, b in re.findall(r'\|(\d+)=>0x([0-9a-f]+)', seg)}

Wd = table('Wd', 'def We:')
We = table('We', 'def Kf')
K8 = int(re.search(r'def K8:ℕ:=0x([0-9a-f]+)', t4).group(1), 16)
T = int(re.search(r'def T:ℕ:=0x([0-9a-f]+)', t4).group(1), 16)
M3 = [(int(a), int(b), c == 'true', int(x, 16))
      for a, b, c, x in re.findall(r'\((\d+),(\d+),(true|false),0x([0-9a-f]+)\)', t4)]
Qc = int(re.search(r'def Qc:ℕ:=0x([0-9a-f]+)', t4).group(1), 16)
M4 = int(re.search(r'def M4:ℕ:=0x([0-9a-f]+)', t4).group(1), 16)

tb = lambda x, i: (x >> i) & 1 == 1

# --- replay of the bit search that decides which n are settled by rule 1 ----
def Wf(p, b, d):
    s = b
    for i in range(d): s = s | (s << (p * (1 << i)))
    return s
S_ = lambda p: ((1 << (p - 1)) - 1) << 1
B = [(1 << 4201) - 2] + [Wf(p, S_(p), d) for p, d in
                         ((2, 12), (3, 11), (5, 10), (7, 10), (11, 9), (13, 9), (17, 8), (19, 8), (23, 8), (29, 8), (31, 8))]
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def K7(d):
    if not tb(T, d): return None
    c = B[0]
    for p, x in zip(PR[:4], B[1:5]):
        if d % p == 0: c &= x
    if d < 11: return c
    for p, x in zip(PR[4:], B[5:]):
        if d % p == 0: c &= x
    return c

def Kc(z, y, a, lst, v):
    for b in lst:
        if v == 0: return 0
        if a < b:
            if not tb(T, b - a): continue
            w = (((y & (z >> b)) >> (b + 1)) << (b + 1)) & v
            if w != 0:
                t = K7(b - a)
                if t is not None: v = v ^ (w & t)
    return v

def Kj(v, lst, rem):
    for i, a in enumerate(lst):
        if rem == 0: return 0
        rem = Kc(v, v >> a, a, lst[i + 1:], rem)
    return rem

def bits(x):
    out, i = [], 0
    while x:
        if x & 1: out.append(i)
        x >>= 1; i += 1
    return out

WIDTH = {1: 14, 2: 16, 3: 16, 4: 21, 5: 40, 6: 38, 7: 21}

def unpack(rule, b):
    """Parameters in the notation of Proposition 4.6."""
    if rule == 1: return {'a': b & 31, 'b': (b >> 5) & 31}
    if rule in (2, 3): return {'a': b & 63, 'b': (b >> 6) & 63}
    if rule == 4: return {'a': b & 63, 'b': (b >> 6) & 63, 'u': (b >> 12) & 31}
    if rule == 5:
        w = b & 63
        return {'w': w, 'a': (b >> 6) & 31, 'b': (b >> 11) & 63, 'a2': (b >> 17) & 63, 'b2': (b >> 23) & 63,
                'u': (b >> 29) & 7, 'v': 2 * w + ((b >> 32) & 15)}
    if rule == 6:
        w = b & 63
        e, y = (b >> 17) & 63, (b >> 23) & 63
        return {'w': w, 'a': (b >> 6) & 31, 'b': (b >> 11) & 63, 'a2': e, 'b2': y,
                'u': (b >> 30) & 15, 'v': 2 * w + (2 * e if ((b >> 29) & 1) == 0 else 2 * y)}
    if rule == 7:
        return {'w': 1, 'a': 0, 'b': 0, 'a2': b & 63, 'b2': (b >> 6) & 63,
                'u': (b >> 12) & 1, 'v': 2 + ((b >> 13) & 15)}
    raise ValueError(rule)

witness_pairs = {(p[0], p[1]) for p in M3} | {(4, 5), (11, 11)}
certs = []
rule1_direct = 0
for m in range(3, 159):
    y = Wd.get(m, 0)
    r = (m + 1) // 2
    v = (24999 // m + 1) // 2
    cand = [0] + bits(y & ((1 << (v if v < 255 else 255)) - 1))[:46]
    s = Kj(y, cand, ((1 << (v + 1)) - 1) ^ ((1 << r) - 1))
    left = set(bits(s))
    rule1_direct += sum(1 for n in range(m, 25000 // m + 2) if m * n < 25000 and (n + 1) // 2 not in left)
    st = We.get(m, 0)
    for k in sorted(left):
        for n in (2 * k - 1, 2 * k):
            if not (3 <= m <= n and m * n < 25000): continue
            if (st & 15) == 0:
                assert (m, n) in witness_pairs, (m, n)
                certs.append({'m': m, 'n': n, 'rule': 'witness'})
                st >>= 4
                continue
            rule, tr = st & 7, ((st >> 3) & 1) == 1
            par = unpack(rule, st >> 4)
            certs.append({'m': m, 'n': n, 'rule': 5 if rule == 7 else rule, 'transposed': tr, **par})
            st >>= WIDTH[rule]
    assert st == 0, m

paths = []
for (m, n, sw, X) in M3:
    rows, cols = (n, m) if sw else (m, n)
    paths.append({'m': m, 'n': n, 'transposed': sw, 'rows': rows, 'cols': cols,
                  'path': [(X >> (7 * j)) & 127 for j in range(cols)]})
grids = []
for (m, n, G) in ((4, 5, Qc), (11, 11, M4)):
    cells = [((G >> (8 * i)) & 255) + 1 for i in range(m * n)]
    grids.append({'m': m, 'n': n, 'labels': [cells[r * n:(r + 1) * n] for r in range(m)]})

json.dump({'rule1_direct_pairs': rule1_direct, 'certificates': certs, 'paths': paths, 'grids': grids},
          open(sys.argv[2], 'w'), separators=(',', ':'))
print('pairs settled by rule 1 on (m, n) in the Lean proof:', rule1_direct)
print('other certificates:', len(certs), '; explicit paths:', len(paths), '; explicit labelings:', len(grids))
