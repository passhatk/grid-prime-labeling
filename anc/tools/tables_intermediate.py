#!/usr/bin/env python3
"""Regenerate the tables of Section 5 and Appendix C from the interval certificates.

usage: tables_intermediate.py data/intermediate_certificates.json OUTDIR

Imports the checker (checkers/check_intermediate.py) and evaluates exactly the
same integer quantities; nothing is typed by hand.
"""
import json, os, sys
from math import log

if not __debug__:
    sys.exit('Do not run this script with the option -O.')
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'checkers'))
import check_intermediate as CI
S = CI.S
recs = json.load(open(sys.argv[1])); out = sys.argv[2]
def num(x):
    s = str(x); return s if len(s) <= 4 else '{:,}'.format(x).replace(',', '{,}')
def pw(x):   # 2^k for exact powers of two that are at least 2^24
    return ('2^{%d}' % (x.bit_length() - 1)) if x & (x - 1) == 0 and x >= 2**24 else num(x)
def dec(x, d=9):
    s = str(x).rjust(d + 1, '0'); return s[:-d] + '.' + s[-d:]
def up(x, k=6):      # x in units of 1e-9, rounded UP to k decimals
    return dec(-((-x)//10**(9-k)), k)
def dn(x, k=6):      # rounded DOWN to k decimals
    return dec(x//10**(9-k), k)

def budget(r):
    w_s = (r['w_num']*S)//10000; e = [p['eps'] for p in r['pairs']]
    cost = (CI.cdiv((3*S - 15*w_s)*e[0], 15*S) + CI.cdiv(3*e[1], 15) + CI.cdiv(e[2], 15) + CI.cdiv(e[3], 15)
            + CI.cdiv(3*e[4], 15) + CI.cdiv(e[5], 15) + CI.cdiv(e[6], 15) + CI.cdiv(e[7], 15) + CI.cdiv(e[8], 15))
    return cost + CI.cdiv(4*S, r['sq_lo']) + CI.cdiv(104*S, r['N_lo'])

# ---- Table: the fifteen intervals
rows = []
for r in recs:
    assert CI.check_interval(r, verbose=False)
    steps = sum(len(p['knots']) for p in r['pairs'])
    rows.append('$%d$ & $%s$ & $%s$ & $%.4f$ & $%d$ & $%d$ & $%d$ & $%d$ & $%s$ \\\\' % (
        r['index'], pw(r['N_lo']), pw(r['N_hi']), r['w_num']/10000, r['rq'], r['r_tail'] - 1,
        len(r['cov_taus']), steps, up(budget(r))))
open(os.path.join(out, 'gen-int-intervals.tex'), 'w').write('\n'.join(rows) + '\n')

# ---- Table: epsilon(A, D)
rows = []
for r in recs:
    rows.append('$%d$ & ' % r['index'] + ' & '.join('$%d$' % p['eps'] for p in r['pairs']) + ' \\\\')
open(os.path.join(out, 'gen-int-eps.tex'), 'w').write('\n'.join(rows) + '\n')
rows = []
for r in recs:
    rows.append('$%d$ & ' % r['index'] + ' & '.join('$%d$' % len(p['knots']) for p in r['pairs']) + ' \\\\')
open(os.path.join(out, 'gen-int-steps.tex'), 'w').write('\n'.join(rows) + '\n')

# ---- Table: prime-count certificates (units of 1e-9, as evaluated by the checker)
rows = []
for r in recs:
    N_lo, sq_lo, sq8_lo, w = r['N_lo'], r['sq_lo'], r['sq8_lo'], r['w_num']
    half = N_lo//2
    num_pi = CI.L2_LO - CI.cdiv(r['q_lo']*CI.L2_HI, 8*half); den_pi = CI.cdiv(r['q_ub']*CI.L2_HI, 8)
    piE = (num_pi*S)//den_pi
    sub = CI.cdiv(S, sq_lo) + CI.cdiv(2*S, N_lo-1) + CI.cdiv(S, 2*sq_lo*half)
    num_N = 2*CI.L2_LO - CI.cdiv(2*r['q_N_lo1']*CI.L2_HI, 8*N_lo); den_N = CI.cdiv(r['q_N_ub']*CI.L2_HI, 8)
    piO = (num_N*S)//den_N
    den_buf = (r['p_lb']*CI.L2_LO)//8
    beta = CI.cdiv(2*CI.L2_HI*S, 8*den_buf) + CI.cdiv(S, sq8_lo)
    need = CI.cdiv(2*S, sq_lo) + CI.cdiv(8*S, N_lo-1)
    eW = w*100000
    assert eW + sub <= piE and eW + beta <= piO and need + beta <= piE and beta <= S
    # floating-point sanity check of the certified bounds against the exact definitions of the paper
    piE_f = (log(2) - log(half+1)/half)/log(r['N_hi']//2); piO_f = 2*(log(2) - log(N_lo+1)/N_lo)/log(r['N_hi'])
    beta_f = log(2)/(4*log(N_lo//32)) + 1/sq8_lo
    assert piE/S <= piE_f and piO/S <= piO_f and beta/S >= beta_f, r['index']
    # the six-decimal figures printed below must themselves exhibit the three comparisons
    assert up(eW + sub) <= dn(piE) and up(eW + beta) <= dn(piO) and up(need + beta) <= dn(piE), r['index']
    rows.append('$%d$ & $%d$ & $%d$ & $%d$ & $%d$ & $%d$ & $%s$ & $%s$ & $%s$ & $%s$ & $%s$ & $%s$ \\\\' % (
        r['index'], r['q_ub'], r['q_lo'], r['p_lb'], r['q_N_ub'], r['q_N_lo1'],
        dn(piE), dn(piO), up(beta), up(eW + sub), up(eW + beta), up(need + beta)))
open(os.path.join(out, 'gen-int-primes.tex'), 'w').write('\n'.join(rows) + '\n')

# ---- Table: cover thresholds and costs
rows = []
for r in recs:
    if not r['cov_taus']: continue
    cells = ['$%.3f$:\\,$%s$' % (t/S, up(CI.exact_cover(r['N_hi'], t, CI.cdiv(30*S, r['N_lo'])), 5)) for t in r['cov_taus']]
    rows.append('$%d$ & %s \\\\' % (r['index'], ', '.join(cells)))
open(os.path.join(out, 'gen-int-cover.tex'), 'w').write('\n'.join(rows) + '\n')

# ---- an example chain: interval 12, pair ((0,1),(1,0))
def chain(r, pi):
    w_s = (r['w_num']*S)//10000
    cov = [(t, CI.exact_cover(r['N_hi'], t, CI.cdiv(30*S, r['N_lo']))) for t in r['cov_taus']]
    A, D = CI.PAIRS[pi]; pr = r['pairs'][pi]
    p = CI.pair_pre(r, w_s, cov, A, D); eps = pr['eps']; cur = eps; rows = []
    for j, kn in enumerate(pr['knots'], 1):
        nxt = CI.step(p, eps, cur, kn); typ, cert = kn
        kind = '1' if typ == 'S' else '2'
        if cert[0] == 'x': hit = '$\\mathrm X$, $k=%d$' % CI.KS[cert[1]]
        elif cert[0] == 'y': hit = '$\\mathrm Y$, $k=%d$, $r=%s$' % (CI.KS[cert[1]], dec(cert[2]))
        else: hit = '$\\mathrm C$, $t=%.3f$' % (cov[cert[1]][0]/S)
        rows.append('$%d$ & %s & %s & $%s$ & $%s$ \\\\' % (j, kind, hit, dec(cur), dec(nxt)))
        cur = nxt
    assert cur == S
    return rows, p, eps
rows, p, eps = chain(recs[11], 7)
open(os.path.join(out, 'gen-int-example.tex'), 'w').write('\n'.join(rows) + '\n')
print('example chain parameters (interval 12, pair ((0,1),(1,0))):', {k: v for k, v in p.items() if k not in ('cov',)}, 'eps', eps)
print('tables written to', out)
