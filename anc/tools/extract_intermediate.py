#!/usr/bin/env python3
"""Extract the certificates for the intermediate grids from the Lean proof.

usage: extract_intermediate.py PROOF.lean OUT.json

The Lean proof (namespace Tier3) stores the fifteen interval certificates of
Section 5 as the definitions r1, ..., r15.  Each of them consists of twelve
numbers, the list of cover thresholds, and, for each of the nine pairs of
masks, the number 10^9 * epsilon(A, D) together with the chain of steps,
which the Lean file packs into a single natural number.  This script unpacks
that number in the same way as the Lean file does and writes all fifteen
records as plain JSON.

The output is checked, independently of Lean, by
checkers/check_intermediate.py.
"""
import re, json, sys

if not __debug__:
    sys.exit('Do not run this script with the option -O.')
src=open(sys.argv[1],encoding='utf-8').read()
t3=src[src.index('namespace Tier3'):src.index('end Tier3')]
def decode(n):
    out=[]
    fuel=50
    while fuel>0 and n!=0:
        fuel-=1
        tag=n%16; v=(n//16)%16
        if tag==1: out.append(['S',['x',v]]); n//=256
        elif tag==2: out.append(['A',['x',v]]); n//=256
        elif tag==3: out.append(['S',['c',v]]); n//=256
        elif tag==4: out.append(['A',['c',v]]); n//=256
        elif tag==5: out.append(['S',['y',v,(n//256)%268435456]]); n//=68719476736
        elif tag==6: out.append(['A',['y',v,(n//256)%268435456]]); n//=68719476736
        else: break
    assert n==0, "undecoded remainder"
    out.reverse()   # Lean conses each decoded knot onto the accumulator
    return out
recs=[]
for i in range(1,16):
    m=re.search(r'private def r%d : Z0x := ⟨(.*?)⟩\n'%i,src,re.S)
    body=m.group(1)
    head=re.match(r'\s*(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[(.*?)\], \[(.*)\]\s*$',body,re.S)
    f=[int(x) for x in head.groups()[:12]]
    taus=[int(x) for x in head.group(13).split(',') if x.strip()]
    pairs=re.findall(r'\((\d+),\s*dK (0x[0-9a-f]+|\d+)\)',head.group(14))
    assert len(pairs)==9
    keys=['N_lo','sq_lo','sq8_lo','N_hi','w_num','q_ub','q_lo','p_lb','q_N_ub','q_N_lo1','r_tail','rq']
    rec=dict(zip(keys,f)); rec['index']=i; rec['cov_taus']=taus
    rec['pairs']=[{'eps':int(a),'knots':decode(int(b,0))} for a,b in pairs]
    recs.append(rec)
json.dump(recs,open(sys.argv[2],'w'))
print('intervals:',len(recs),'knots per pair:',[[len(p['knots']) for p in r['pairs']] for r in recs][:3],'...')
print('total knots:',sum(len(p['knots']) for r in recs for p in r['pairs']))
from collections import Counter
c=Counter((k[0],k[1][0]) for r in recs for p in r['pairs'] for k in p['knots']); print(c)
print('k-indices used by x:',sorted(set(k[1][1] for r in recs for p in r['pairs'] for k in p['knots'] if k[1][0]=='x')),'by y:',sorted(set(k[1][1] for r in recs for p in r['pairs'] for k in p['knots'] if k[1][0]=='y')))
