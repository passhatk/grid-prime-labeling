#!/usr/bin/env python3
"""Independent checker for the intermediate-regime certificates (25,000 <= mn <= 2^84).

The script recomputes the moment table (Table 5.2), checks that the intervals
of the certificate file form a chain from 25,000 to 2^84, and evaluates the
certificate of each interval as specified in Appendix C of the paper: the
conditions on the parameters and on the prime counts (Section 5.2), the nine
chains of levels, and the budget inequality.  A certificate is accepted only
if it has the format described in Appendix C.1; in particular all its numbers
must be non-negative integers.

Pure integer arithmetic; no dependencies.  Usage: check_intermediate.py [certificates.json]
(the default is ../data/intermediate_certificates.json).
"""
import json, os, sys
from math import isqrt

if not __debug__:
    sys.exit('Do not run this script with the option -O.')

S = 10**9                    # scale for densities
L2_LO, L2_HI = 6931471803, 6931471808   # 10^10 * log 2 lies strictly between these
KS = [2, 3, 4, 5, 6, 8]      # moment exponents

def cdiv(a, b):              # ceiling division of naturals (truncated subtraction as in Lean)
    return (a + b - 1) // b if a + b >= 1 else 0
def tsub(a, b):              # truncated subtraction
    return a - b if a >= b else 0

Q = [p for p in range(11, 998) if all(p % d for d in range(2, isqrt(p) + 1))]
assert len(Q) == 164

# ---------------------------------------------------------------- moment table (Table 5.2)
def moment_table():
    DP = 10**18
    def step(a, ds):         # ds[j-1] = divisor for multiplicity j
        from math import comb
        out = [0]*9
        for m in range(1, 9):
            out[m] = sum(cdiv(comb(m, j)*a[m-j], ds[j-1]) for j in range(1, m+1))
        return out
    add = lambda a, b: [x+y for x, y in zip(a, b)]
    r0 = [DP]+[0]*8; rz = [0]*9
    l0, l1, l2, l3, c0, c1, c2, h = r0, rz, rz, rz, r0, rz, rz, r0
    for q in reversed(Q):    # Lean folds from the end of the list
        dl = [q**(j+1) for j in range(1, 9)]          # q^2..q^9
        dc = [q**j for j in range(1, 9)]              # q^1..q^8
        r = isqrt(q); dh = [r*q**j for j in range(1, 9)]
        nl1 = add(l1, step(l0, dl)); nl2 = add(l2, step(l1, dl))
        nl3 = add(add(l3, step(l2, dl)), step(l3, dl))
        nc1 = add(c1, step(c0, dc)); nc2 = add(c2, step(c1, dc)); nh = add(h, step(h, dh))
        l1, l2, l3, c1, c2, h = nl1, nl2, nl3, nc1, nc2, nh
    T = {}
    for k in KS:
        T[k] = dict(tot=cdiv(l0[k]+l1[k]+l2[k]+l3[k], 10**6), m12=cdiv(l1[k]+l2[k], 10**6),
                    m3=cdiv(l3[k], 10**6), c12=cdiv(c1[k]+c2[k], 10**6), mh=cdiv(h[k], 10**6))
    return T
TBL = moment_table()
TBL_PAPER = {2:(2615546220,2615546220,0,1044258458790,33756654912),3:(284585437,266263095,18322343,90192847371,7710471085),
       4:(36423857,30238219,6185639,9422307328,1934185401),5:(5310655,3721962,1588694,1078988607,522688451),
       6:(862352,487914,374439,130638560,150182395),8:(29255,9635,19620,2179920,14378376)}

# ---------------------------------------------------------------- masks
MASKS = [(0,0),(1,0),(0,1),(1,1)]          # (3 | x, 5 | x)
c4 = lambda M: (1 if M[0] else 2)*(1 if M[1] else 4)
g4 = lambda M: (3 if M[0] else 1)*(5 if M[1] else 1)
PAIRS = [((0,0),(0,0)),((0,0),(1,0)),((0,0),(0,1)),((0,0),(1,1)),((1,0),(0,0)),((1,0),(0,1)),((0,1),(0,0)),((0,1),(1,0)),((1,1),(0,0))]

# ---------------------------------------------------------------- exact cover
def s_max_diff(N_hi, prod, lst):
    n = 0
    for q in lst:
        if prod*q <= N_hi: n += 1; prod *= q
        else: break
    return n
def cov_tri(N_hi, tc, c_div, q1, q2, s_max, lst):
    tot = 0
    for q3 in lst:
        if q1*q2*q3 > N_hi: break
        if S*(q2*q3 + q1*q3 + tsub(s_max, 2)*q1*q2) < tc*q1*q2*q3: break
        tot += cdiv(S, q1*q2*q3) + c_div
    return tot
def cov_inner(N_hi, tc, c_div, q1, lst):
    tot = 0
    for i, q2 in enumerate(lst):
        t2 = lst[i+1:]
        if q1*q2 > N_hi: break
        s_max = 2 + s_max_diff(N_hi, q1*q2, t2)
        if S*(q2 + (s_max-1)*q1) < tc*q1*q2: break
        pd = cdiv(S, q1*q2) + c_div
        if S*(q1+q2) >= tc*q1*q2 or s_max <= 2: step = pd
        else: step = min(pd, cov_tri(N_hi, tc, c_div, q1, q2, s_max, t2))
        tot += step
    return tot
def exact_cover(N_hi, tc, c_div):
    tot = 0
    for i, q1 in enumerate(Q):
        if q1*q1 > N_hi: break
        tot += cov_inner(N_hi, tc, c_div, q1, Q[i+1:])
    return tot

# ---------------------------------------------------------------- prime-count checks
def check_prime_bounds(r):
    N_lo, sq_lo, sq8_lo, N_hi, w = r['N_lo'], r['sq_lo'], r['sq8_lo'], r['N_hi'], r['w_num']
    q_ub, q_lo, p_lb, q_N_ub, q_N_lo1 = r['q_ub'], r['q_lo'], r['p_lb'], r['q_N_ub'], r['q_N_lo1']
    half = N_lo//2
    num_pi = tsub(L2_LO, cdiv(q_lo*L2_HI, 8*half)); den_pi = cdiv(q_ub*L2_HI, 8)
    if den_pi == 0: return False
    pi_frac = (num_pi*S)//den_pi
    sqrt_sub = cdiv(S, sq_lo) + cdiv(2*S, N_lo-1) + cdiv(S, 2*sq_lo*half)
    num_N = tsub(2*L2_LO, cdiv(2*q_N_lo1*L2_HI, 8*N_lo)); den_N = cdiv(q_N_ub*L2_HI, 8)
    if den_N == 0: return False
    pi_N = (num_N*S)//den_N
    den_buf = (p_lb*L2_LO)//8
    if den_buf == 0: return False
    buf_ub = cdiv(2*L2_HI*S, 8*den_buf) + cdiv(S, sq8_lo)
    buf_need = cdiv(2*S, sq_lo) + cdiv(8*S, N_lo-1)
    return all([25000 <= N_lo, N_lo <= N_hi, sq_lo*sq_lo <= N_lo < (sq_lo+1)**2,
        sq8_lo*sq8_lo <= 8*N_lo < (sq8_lo+1)**2,
        (N_hi//2)**8 <= 2**q_ub, (N_lo//2+1)**8 <= 2**q_lo, 2**p_lb <= (N_lo//32)**8, p_lb > 0,
        N_hi**8 <= 2**q_N_ub, (N_lo+1)**8 <= 2**q_N_lo1,
        cdiv(q_lo*L2_HI, 8*half) <= L2_LO, sqrt_sub <= pi_frac, w*100000 <= pi_frac - sqrt_sub,
        cdiv(2*q_N_lo1*L2_HI, 8*N_lo) <= 2*L2_LO, buf_ub <= pi_N, w*100000 <= pi_N - buf_ub,
        buf_ub <= pi_frac, buf_need <= pi_frac - buf_ub, buf_ub <= S,
        65 <= (w*half)//10000, w <= 1999, 50000 <= w*sq_lo])

# ---------------------------------------------------------------- per-pair parameters
def sub_class(N_lo, w_s, M):          # relative deficiency of a reduced class
    return (cdiv(15*w_s, 8) if M == (0,0) else 0) + cdiv(30*S, N_lo)
def outer_f(N_lo, sq_lo, D):
    if D in ((0,1),(1,1)): return cdiv(60*S, c4(D)*N_lo)
    return cdiv(cdiv(15*S, sq_lo) + cdiv(90*S, N_lo), c4(D))
def ratio_class(N_lo, w_s, M): return cdiv(S*S, S - sub_class(N_lo, w_s, M))
def ratio_U(N_lo, sq_lo, w_s, D): return cdiv(S*S, S - sub_class(N_lo, w_s, D) - outer_f(N_lo, sq_lo, D))
def f7(N_lo, rM): return cdiv(rM, 7) + cdiv(30*rM, N_lo)
def moment_bound(N_lo, sq_lo, even, M, rM, k):
    t = TBL_PAPER[k]; mtot, m12, m3, c12, mh = t
    c_div = cdiv(30*rM, N_lo); crt_sq = cdiv(30*rM, sq_lo)
    fac3 = cdiv(30*rM, (2 if even else 1)*g4(M)*c4(M))
    b = cdiv(m12*rM, S) + cdiv(c_div*c12, S) + cdiv(fac3*m3, S)
    s = cdiv(mtot*rM, S) + cdiv(crt_sq*mh, S)
    return min(b, s)
def sub_ok(N_lo, sq_lo, w_s, A, D):
    ok = sub_class(N_lo, w_s, A) < S and sub_class(N_lo, w_s, D) + outer_f(N_lo, sq_lo, D) < S
    if D[0]:
        DL = (0,0) if D == (1,0) else (1,0)
        ok = ok and sub_class(N_lo, w_s, DL) < S and f7(N_lo, ratio_class(N_lo, w_s, DL)) < S
    return ok
def pair_pre(r, w_s, cov, A, D):
    N_lo, sq_lo, rt, rq = r['N_lo'], r['sq_lo'], r['r_tail'], r['rq']
    rO = ratio_class(N_lo, w_s, A); rU = ratio_U(N_lo, sq_lo, w_s, D)
    cO = cdiv(30*rO, N_lo); cU = cdiv(30*rU, N_lo)
    near_safe = D in ((0,1),(0,0))
    eX = 4*(cdiv((rt-1)*rO, 1009) + (rq+rt-1)*cO) + (2*(cdiv(32*rO, N_lo) + cO) if near_safe else 0)
    eY = 4*(cdiv((rt-1)*rU, 1009) + (rq+rt-1)*cU) + (4*cdiv(30*rU, c4(D)*N_lo) if near_safe else 0)
    ewX = [moment_bound(N_lo, sq_lo, True, D, rU, k) for k in KS]
    ewY = [moment_bound(N_lo, sq_lo, False, A, rO, k) for k in KS]
    has_left = D in ((1,0),(1,1))
    eY7, ewXL = eY, ewX
    if has_left:
        DL = (0,0) if D == (1,0) else (1,0)
        rEL = ratio_class(N_lo, w_s, DL); f7L = f7(N_lo, rEL)
        ewEL = [moment_bound(N_lo, sq_lo, True, DL, rEL, k) for k in KS]
        left_share = cdiv(cdiv(cdiv(15*S, sq_lo) + cdiv(60*S, N_lo), c4(D))*rU, S)
        eY7 = eY + left_share
        lfac = cdiv(left_share*S, S - f7L)
        ewXL = [x + cdiv(lfac*e, S) for x, e in zip(ewX, ewEL)]
    f7A = f7(N_lo, rO); f7D = f7(N_lo, rU)
    cut0 = cdiv(cdiv(cdiv(15*S, sq_lo) + cdiv(90*S, N_lo), c4(D))*rU, S)
    u0 = tsub(tsub(S, f7D), cut0)
    return dict(rO=rO, rU=rU, f7A=f7A, eX=eX, eY=eY, eY7=eY7, u0=u0, ewX=ewX, ewXL=ewXL, ewY=ewY, cov=cov)

def hit(a, p, eY, ewX, cap, cert):
    kind = cert[0]
    if kind == 'x':
        ki = cert[1]
        if ki >= len(KS) or a <= p['eX']: return 0
        k = KS[ki]; tau = ((a - p['eX'])*S)//p['rO']
        if tau == 0: return 0
        return tsub(cap, cdiv(4**k*ewX[ki]*S**k, 1000*tau**k))
    if kind == 'y':
        ki, rt = cert[1], cert[2]
        if ki >= len(KS) or rt <= 0: return 0     # the bound (Y) requires r > 0
        k = KS[ki]
        if a > 0 and p['ewY'][ki]*S**k <= 1000*a*rt**k:
            return tsub(cap, eY + cdiv(4*p['rU']*rt, S))
        return 0
    if kind == 'c':
        idx = cert[1]
        if idx >= len(p['cov']): return 0
        tc, d = p['cov'][idx]
        if cdiv(p['rO']*d, S) < a: return tsub(cap, eY + cdiv(4*p['rU']*tc, S))
        return 0
    return 0
def step(p, eps, cur, knot):
    typ, cert = knot
    if typ == 'S':      # all of T against the part of the strip whose neighbors avoid multiples of 7
        return min(S, hit(cur, p, p['eY'], p['ewX'], p['u0'], cert) + eps)
    if typ == 'A':      # T without its multiples of 7 against the whole strip
        h = hit(cur - p['f7A'], p, p['eY7'], p['ewXL'], S, cert) if p['f7A'] < cur else 0
        return min(S, h + eps)
    raise ValueError(typ)

def is_nat(x):               # a non-negative integer (True and False are not accepted)
    return type(x) is int and x >= 0
SCALARS = ('index', 'N_lo', 'N_hi', 'w_num', 'sq_lo', 'sq8_lo', 'rq', 'r_tail',
           'q_ub', 'q_lo', 'p_lb', 'q_N_ub', 'q_N_lo1')
def well_formed(r):
    """The format of Appendix C.1: all numbers are non-negative integers, N_lo >= 25000, the square
    roots and r_tail are positive, and so is the parameter of every bound (Y)."""
    if not (isinstance(r, dict) and set(r) == set(SCALARS) | {'cov_taus', 'pairs'}): return False
    if not all(is_nat(r[k]) for k in SCALARS): return False
    if r['N_lo'] < 25000 or r['sq_lo'] < 1 or r['sq8_lo'] < 1 or r['r_tail'] < 1: return False
    if not (isinstance(r['cov_taus'], list) and all(is_nat(t) for t in r['cov_taus'])): return False
    if not isinstance(r['pairs'], list): return False
    for pr in r['pairs']:
        if not (isinstance(pr, dict) and set(pr) == {'eps', 'knots'}): return False
        if not (is_nat(pr['eps']) and isinstance(pr['knots'], list)): return False
        for kn in pr['knots']:
            if not (isinstance(kn, list) and len(kn) == 2 and kn[0] in ('S', 'A') and isinstance(kn[1], list)):
                return False
            cert = kn[1]
            if not (cert and cert[0] in ('x', 'y', 'c') and len(cert) == (3 if cert[0] == 'y' else 2)):
                return False
            if not all(is_nat(x) for x in cert[1:]): return False
            if cert[0] == 'y' and cert[2] < 1: return False
    return True

def check_interval(r, verbose=True):
    if not well_formed(r):
        if verbose: print('a record does not have the format described in Appendix C.1  => FAIL')
        return False
    ok = check_prime_bounds(r)
    N_lo, N_hi = r['N_lo'], r['N_hi']
    ok = ok and N_hi < 1009**r['r_tail']
    prod = 1
    for q in Q[:r['rq']+1]: prod *= q
    ok = ok and N_hi < prod and all(t >= 130000000 for t in r['cov_taus'])
    cov = [(t, exact_cover(N_hi, t, cdiv(30*S, N_lo))) for t in r['cov_taus']]
    w_s = (r['w_num']*S)//10000
    ok = ok and 15*w_s <= 3*S and len(r['pairs']) == 9
    traj = []
    for (A, D), pr in zip(PAIRS, r['pairs']):
        eps = pr['eps']
        good = sub_ok(N_lo, r['sq_lo'], w_s, A, D) and 0 < eps <= S
        cur = eps
        if good:
            p = pair_pre(r, w_s, cov, A, D)
            for kn in pr['knots']: cur = step(p, eps, cur, kn)
        good = good and cur >= S
        traj.append((eps, len(pr['knots']), good))
        ok = ok and good
    e = [pr['eps'] for pr in r['pairs']]
    cost = (cdiv((3*S - 15*w_s)*e[0], 15*S) + cdiv(3*e[1], 15) + cdiv(e[2], 15) + cdiv(e[3], 15)
            + cdiv(3*e[4], 15) + cdiv(e[5], 15) + cdiv(e[6], 15) + cdiv(e[7], 15) + cdiv(e[8], 15))
    lhs = cost + cdiv(4*S, r['sq_lo']) + cdiv(104*S, N_lo)
    ok = ok and lhs <= w_s
    if verbose:
        print(f"interval {r['index']:2d}  [{N_lo}, {N_hi}]  e_W={w_s}  budget {lhs} <= {w_s}: {lhs <= w_s}  "
              f"pairs ok: {sum(g for _,_,g in traj)}/9  steps: {sum(n for _,n,_ in traj)}  => {'PASS' if ok else 'FAIL'}")
    return ok

if __name__ == '__main__':
    default = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'intermediate_certificates.json')
    with open(sys.argv[1] if len(sys.argv) > 1 else default) as fh:
        recs = json.load(fh)
    tbl_ok = all(tuple(TBL[k][x] for x in ('tot','m12','m3','c12','mh')) == TBL_PAPER[k] for k in KS)
    print('moment table recomputed and equal to Table 5.2:', tbl_ok)
    formed = isinstance(recs, list) and len(recs) > 0 and all(well_formed(r) for r in recs)
    chain = formed and (recs[0]['N_lo'] == 25000 and recs[-1]['N_hi'] == 2**84
                        and all(a['N_hi'] == b['N_lo'] for a, b in zip(recs, recs[1:])))
    print('intervals chain from 25000 to 2^84:', chain)
    res = [check_interval(r) for r in recs] if formed else [False]
    allok = tbl_ok and chain and all(res)
    print('ALL CHECKS PASSED' if allok else 'SOME CHECK FAILED')
    sys.exit(0 if allok else 1)
