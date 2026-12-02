#!/usr/bin/env python3
"""Ladders P_2 x P_n: the construction of Section 3, checked independently of Lean.

The script implements the list L(n) of Section 3 literally, in the notation of
the paper, and verifies

  (1) the description of the sets W and J by congruences (Section 3.2);
  (2) the seam conditions of Lemma 3.4, for k < 5000;
  (3) the facts (R1)-(R5) used in the proof of Proposition 3.7;
  (4) Lemma 3.6(a)-(c) for the pairs that do not belong to a chain: for every
      pair and every two consecutive pairs of the transition blocks (Tables
      3.1 and 3.2) the hypotheses of Lemma 3.3 on the offsets, as listed in
      Appendix A, including the three congruences for the entries with
      difference 11; and, directly, the parities and all greatest common
      divisors for all centers with s < 400;
  (5) Lemma 3.6(d),(e) and the bound "all entries are at most N", for s < 400
      and all even N in windows around c, 11c and 121c;
  (6) Lemma 3.5, for all multiples c < 84,000 of 105 with 11 not dividing c
      and all t <= 4;
  (7) that the lists of Theorem 3.8 (n <= 3) and L(n) (n >= 4) are valid
      cross lists, for all n up to a bound and for further values of n near
      which the chains change;
  (8) if the LaTeX source of the paper is present (../../sections/ladders.tex
      relative to this file, or the file given by --paper): that Tables 3.1
      and 3.2, as printed, define the blocks used here.

usage:
  check_ladders.py                 # all checks; (7) for n <= 3000 and near block boundaries
  check_ladders.py --max 20000     # larger range for (7) (quadratic time)
  check_ladders.py --show 10       # print L(10)
  check_ladders.py --paper FILE    # the LaTeX source of Section 3, for (8)
  check_ladders.py --tex DIR       # write the generated tables of the paper to DIR

Only the Python standard library is used.
"""
import os
import re
import sys
from math import gcd

if not __debug__:
    sys.exit('Do not run this script with the option -O.')

HERE = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------- notation
def alpha(k): return (6 * k - 5, 6 * k - 4)
def beta(k):  return (6 * k - 3, 6 * k - 2)
def gamma(k): return (6 * k - 1, 6 * k)

W_RES = {25, 27}
J_RES = {2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 24, 29, 32, 34}
def in_W(k): return k % 35 in W_RES
def in_J(k): return k % 35 in J_RES

def chain_A(N, c):
    """[(11c, 11c-1), (121c, 121c-1), ...] over the powers 11^t c < N."""
    out, x = [], 11 * c
    while x < N:
        out.append((x, x - 1)); x *= 11
    return out

def chain_B(N, c):
    """[(11c+1, 11c), (121c+1, 121c), ...] over the powers 11^t c < N."""
    out, x = [], 11 * c
    while x < N:
        out.append((x + 1, x)); x *= 11
    return out

def block_A_case(N, c):
    """Name of the row of Table 3.1 that applies.  Here c = 210 s - 105 is odd and N is even, so that
    the ranges of the table cover all cases."""
    assert N % 2 == 0 and c % 2 == 1
    e = c % 11 == 0
    if N < c - 1: return 'A0'
    if N == c - 1: return 'A1'
    if c + 1 <= N <= c + 5: return 'A2' if e else 'A3'
    if c + 7 <= N <= c + 9: return 'A4' if e else 'A5'
    assert N >= c + 11
    if e: return 'A6'
    if N < 11 * c: return 'A7'
    return 'A8' if (c - 1) % 11 != 0 else 'A9'      # N > 11c

def block_B_case(N, c):
    """Name of the row of Table 3.2 that applies.  Here c = 210 s and N are even."""
    assert N % 2 == 0 and c % 2 == 0
    e = c % 11 == 0
    if N < c - 10: return 'B0'
    if c - 10 <= N <= c - 8: return 'B1'
    if c - 6 <= N <= c - 2: return 'B2'
    if N == c: return 'B3' if e else 'B4'
    assert N > c
    if e: return 'B5'
    if N <= 11 * c: return 'B6'          # the chain is empty unless 11c < N
    return 'B7' if (c + 1) % 11 != 0 else 'B8'

# Blocks as lists of offsets from c; 'CH' / 'CHrev' stand for the chain.
A_ROWS = {
    'A0': [],
    'A1': [(-2, -1)],
    'A2': [(-2, 1)],
    'A3': [(-2, -1), (0, 1)],
    'A4': [(-2, 1), (6, 7)],
    'A5': [(-2, -1), (0, 1), 'ONE', (6, 7)],
    'A6': [(-2, 1), (6, 7), (10, 11)],
    'A7': [(-2, -1), (0, 1), (6, 11), (10, 7)],
    'A8': [(-2, -1), 'CH', (0, 11), (6, 1), (10, 7)],
    'A9': [(6, -1), (0, 11), 'CHrev', (-2, 1), (10, 7)],
}
B_ROWS = {
    'B0': [],
    'B1': [(-11, -10)],
    'B2': [(-7, -6), (-11, -10)],
    'B3': [(-1, 0), 'ONE', (-7, -6), (-11, -10)],
    'B4': [(-1, 0), (-11, -6), (-7, -10)],
    'B5': [(-1, 2), (-7, -6), (-11, -10)],
    'B6': [(1, 2), (-1, 0), (-11, -6), (-7, -10)],
    'B7': [(1, 2), 'CH', (-11, 0), (-1, -6), (-7, -10)],
    'B8': [(1, -6), (-11, 0), 'CHrev', (-1, 2), (-7, -10)],
}

def expand(row, c, chain):
    out, absorbed = [], False
    for item in row:
        if item == 'ONE': out.append((1, 2)); absorbed = True
        elif item == 'CH': out += chain
        elif item == 'CHrev': out += chain[::-1]
        else: out.append((c + item[0], c + item[1]))
    return out, absorbed

def block_A(N, s):
    c = 210 * s - 105
    return expand(A_ROWS[block_A_case(N, c)], c, chain_A(N, c))

def block_B(N, s):
    c = 210 * s
    return expand(B_ROWS[block_B_case(N, c)], c, chain_B(N, c))

def branch_A(N):
    out, absorbed = [], False
    for k in range(1, N // 6 + 80):
        r = k % 35
        if r == 18:
            blk, a = block_A(N, (k + 17) // 35); out += blk; absorbed |= a
        elif r == 19:
            pass
        else:
            if 6 * k - 3 < N: out.append(beta(k))
            if r == 17:
                continue
            if in_W(k):
                if 6 * k - 5 < N: out.append(alpha(k))
            elif in_J(k) and not in_W(k + 1) and 6 * k + 1 < N:
                out.append(alpha(k + 1))
    return out, absorbed

def branch_B(N):
    out, absorbed = [], False
    for k in range(N // 6 + 80, 0, -1):
        r = k % 35
        if r == 0:
            blk, a = block_B(N, k // 35); out += blk; absorbed |= a
        elif r == 34:
            pass
        else:
            if r != 33 and k >= 2 and not in_W(k + 1) and not in_J(k) and 6 * k + 1 < N:
                out.append(alpha(k + 1))
            if 6 * k - 1 < N: out.append(gamma(k))
    return out, absorbed

def L(n):
    if n == 1: return [(1, 2)]
    if n == 2: return [(1, 2), (3, 4)]
    if n == 3: return [(5, 6), (1, 2), (3, 4)]
    N = 2 * n
    la, a1 = branch_A(N)
    lb, a2 = branch_B(N)
    assert not (a1 and a2)
    return ([] if (a1 or a2) else [(1, 2)]) + lb + [(7, 8)] + la

def cross(p, q): return gcd(p[0], q[1]) == 1 and gcd(p[1], q[0]) == 1

def is_valid_cross_list(lst, n):
    flat = [x for p in lst for x in p]
    return (len(lst) == n and sorted(flat) == list(range(1, 2 * n + 1))
            and all(gcd(a, b) == 1 for a, b in lst)
            and all(cross(p, q) for p, q in zip(lst, lst[1:])))

# ------------------------------------------------------------------ checks
def check_residues():
    """The description of W and J in Section 3.2: k lies in W if and only if neither beta_k, beta_{k+1}
    nor gamma_{k+1}, gamma_k cross; and k lies in J if and only if k is not in W, k is not 18 modulo 35,
    and beta_k, beta_{k+1} or gamma_{k+1}, alpha_{k+1} do not cross (see Lemma 3.4)."""
    for k in range(1, 71):
        no_beta = k % 7 == 4 or k % 5 == 2           # (S1)
        no_gamma = k % 5 == 0 or k % 7 == 6          # (S4)
        no_gamma_alpha = k % 5 == 4                  # (S5)
        assert in_W(k) == (no_beta and no_gamma), k
        assert in_J(k) == ((no_beta or no_gamma_alpha) and not in_W(k) and k % 35 != 18), k
        assert no_beta == (not cross(beta(k), beta(k + 1)))
        assert no_gamma == (not cross(gamma(k + 1), gamma(k)))
        assert no_gamma_alpha == (not cross(gamma(k + 1), alpha(k + 1)))
    assert not (W_RES & J_RES) and all((r + 1) % 35 not in W_RES for r in W_RES)
    return True

def check_seams(K=5000):
    """Lemma 3.4: the eight regular seams."""
    for k in range(1, K):
        assert cross(beta(k), beta(k + 1)) == (k % 7 != 4 and k % 5 != 2)
        assert cross(beta(k), alpha(k))
        assert cross(alpha(k), beta(k + 1)) == (k % 7 != 3)
        assert cross(beta(k), alpha(k + 1)) == (k % 5 != 3)
        assert cross(alpha(k + 1), beta(k + 1))
        assert cross(gamma(k + 1), gamma(k)) == (k % 5 != 0 and k % 7 != 6)
        assert cross(gamma(k + 1), alpha(k + 1)) == (k % 5 != 4)
        assert cross(alpha(k + 1), gamma(k))
    return True

def check_routing():
    """(R1)-(R5) in the proof of Proposition 3.7 (all statements are about k mod 35)."""
    for r in range(35):
        if r in W_RES:
            assert r % 7 != 3 and r % 5 != 4                      # (R1)
            assert (r - 1) % 35 not in W_RES and (r - 1) % 35 not in (17, 18, 19)
        if r in J_RES:
            assert r % 5 != 3                                     # (R2)
        if r not in J_RES:
            assert r % 5 != 4                                     # (R3)
        if ((r not in W_RES and r not in J_RES) or (r + 1) % 35 in W_RES) and r != 18:
            assert r % 7 != 4 and r % 5 != 2                      # (R4)
        if (r in J_RES or (r + 1) % 35 in W_RES) and r != 34:
            assert r % 5 != 0 and r % 7 != 6                      # (R5)
    # k = 1 is the only step with k < 2
    assert 1 % 7 != 4 and 1 % 5 != 2 and 1 % 5 != 0 and 1 % 7 != 6
    # seams around the special steps
    assert 16 % 7 != 4 and 16 % 5 != 2          # beta_16 -> beta_17 (nothing inserted: 16 not in J)
    assert 16 not in J_RES and 16 not in W_RES and 17 not in W_RES
    assert 32 % 5 != 0 and 32 % 7 != 6 and 32 in J_RES   # gamma_33 -> gamma_32, nothing inserted
    # which alpha_j are left to the blocks
    for r in range(35):
        j_form = (r not in W_RES) and ((r - 1) % 35 in J_RES)
        b_form = (r not in W_RES) and ((r - 1) % 35 not in J_RES)
        if j_form and (r - 1) % 35 in (17, 18, 19): assert r in (18, 20)
        if b_form and (r - 1) % 35 in (33, 34, 0): assert r in (34, 1)
    return True

def offset_ok(a, b):
    """Lemma 3.3: for 105 | c, a - b odd, |a - b| <= 11: gcd(c+a, c+b) = 1 if
    gcd(a, b, 105) = 1 and (|a - b| != 11 or 11 does not divide c + a).
    Returns 'ok', 'need11' (|a-b| = 11) or 'bad'."""
    assert (a - b) % 2 == 1 and abs(a - b) <= 11
    if gcd(gcd(a, b), 105) != 1: return 'bad'
    return 'need11' if abs(a - b) == 11 else 'ok'

PRED_A, SUCC_A = (-6, -5), (12, 13)      # beta_{35s-18}, beta_{35s-15} as offsets from c = 210s-105
PRED_B, SUCC_B = (5, 6), (-13, -12)      # gamma_{35s+1}, gamma_{35s-2} as offsets from c = 210s

def block_adjacencies(tag):
    """All vertical pairs and all consecutive pairs of offset pairs in the rows of
    Table 3.1 (tag 'A') or Table 3.2 (tag 'B'), including the neighboring regular
    pair before and after the block whenever it can be present.  Chains and the
    pair (1,2) are excluded (they are treated in Lemma 3.5 and by parity)."""
    vert, adj = {}, {}
    rows = A_ROWS if tag == 'A' else B_ROWS
    for name, row in rows.items():
        if not row: continue
        if tag == 'A':   # preceded by beta_{35s-18}; followed by beta_{35s-15} once N >= c + 13
            seq = [PRED_A] + row + ([SUCC_A] if name in ('A6', 'A7', 'A8', 'A9') else [])
        else:            # preceded by gamma_{35s+1} once N >= c + 6; followed by gamma_{35s-2}
            seq = ([PRED_B] if name in ('B5', 'B6', 'B7', 'B8') else []) + row + [SUCC_B]
        for it in row:
            if isinstance(it, tuple): vert.setdefault(it, []).append(name)
        for p, q in zip(seq, seq[1:]):
            if isinstance(p, tuple) and isinstance(q, tuple):
                adj.setdefault((p, q), []).append(name)
    return vert, adj

def rows_occurring(tag, c):
    """The rows of Table 3.1 (tag 'A') or of Table 3.2 (tag 'B') that apply to the center c for some even N."""
    if tag == 'A':
        return {block_A_case(N, c) for N in [c - 3, c - 1, c + 1, c + 3, c + 5, c + 7, c + 9, c + 11, c + 13,
                                               11 * c - 1, 11 * c + 1]}
    return {block_B_case(N, c) for N in [c - 12, c - 10, c - 8, c - 6, c - 4, c - 2, c, c + 2,
                                         11 * c - 2, 11 * c, 11 * c + 2]}

def check_blocks_directly(S=400):
    """Lemma 3.6(a)-(c) for the pairs that do not belong to a chain, tested directly for all centers with
    s < S: parities and coprimality within the pairs, and the crossing of consecutive pairs, in every row
    that applies to the center.  The three congruences of Appendix A are tested as well."""
    for s in range(1, S):
        for tag, c in (('A', 210 * s - 105), ('B', 210 * s)):
            vert, adj = block_adjacencies(tag)
            occ = rows_occurring(tag, c)
            for (a, b), names in vert.items():
                if occ & set(names):
                    assert (c + a) % 2 == 1 and (c + b) % 2 == 0 and gcd(c + a, c + b) == 1, (tag, c, a, b)
            for (p, q), names in adj.items():
                if occ & set(names):
                    assert gcd(c + p[0], c + q[1]) == 1 and gcd(c + p[1], c + q[0]) == 1, (tag, c, p, q)
        c = 210 * s - 105
        if c % 11 != 0: assert (c + 11) % 11 != 0                # {0, 11}: rows A7, A8, A9
        if (c - 1) % 11 == 0: assert (c - 5) % 11 == 7           # {-5, 6}: row A9
        c = 210 * s
        if c % 11 != 0: assert (c - 11) % 11 != 0                # {0, -11}: rows B4, B6, B7, B8
        if (c + 1) % 11 == 0: assert (c + 5) % 11 == 4           # {5, -6}: row B8
    return True

def check_block_contents(S=400):
    """Lemma 3.6(d),(e), the parities, and the bound 'all entries are at most N' of Lemma 3.6(a), for s < S
    and all even N >= 8 in windows around c, 11c and 121c."""
    for s in range(1, S):
        for tag in 'AB':
            c = 210 * s - 105 if tag == 'A' else 210 * s
            for base in (c, 11 * c, 121 * c):
                for N in range(base - 16, base + 18):
                    if N % 2 or N < 8: continue
                    if tag == 'A':
                        blk, one = block_A(N, s)
                        dominoes = [(c - 2, c - 1), (c, c + 1), (c + 6, c + 7), (c + 10, c + 11)]
                        missing = {c - 1, c} if (c % 11 == 0 and c < N) else set()
                        chain = chain_A(N, c) if c % 11 else []
                        assert one == (block_A_case(N, c) == 'A5')
                    else:
                        blk, one = block_B(N, s)
                        dominoes = [(c - 11, c - 10), (c - 7, c - 6), (c - 1, c), (c + 1, c + 2)]
                        missing = {c, c + 1} if (c % 11 == 0 and c < N) else set()
                        chain = chain_B(N, c) if c % 11 else []
                        assert one == (block_B_case(N, c) == 'B3')
                    want = [x for d in dominoes if d[1] <= N and d[0] <= N for x in d if x not in missing]
                    want += [x for pair in chain for x in pair] + ([1, 2] if one else [])
                    got = [x for pair in blk for x in pair]
                    assert sorted(got) == sorted(want) and len(set(got)) == len(got), (tag, s, N)
                    assert all(x <= N for x in got) and all(a % 2 == 1 and b % 2 == 0 for a, b in blk), (tag, s, N)
    return True

def check_blocks():
    """Every pair and every two consecutive pairs of offsets in Tables 3.1/3.2 satisfy the hypotheses of
    Lemma 3.3; a difference of 11 occurs exactly in the cases listed in Appendix A."""
    need11 = set()
    for tag in 'AB':
        vert, adj = block_adjacencies(tag)
        for (a, b), names in vert.items():
            res = offset_ok(a, b)
            assert res != 'bad', (tag, a, b)
            if res == 'need11': need11.add((tag, 'v', (a, b), tuple(names)))
        for (p, q), names in adj.items():
            for (x, y) in ((p[0], q[1]), (p[1], q[0])):
                res = offset_ok(x, y)
                assert res != 'bad', (tag, p, q)
                if res == 'need11': need11.add((tag, 'x', (x, y), tuple(names)))
    # the only places where a difference of 11 occurs, and why 11 does not divide c + a there:
    expected = {
        ('A', 'v', (0, 11), ('A8', 'A9')),      # 11 does not divide c
        ('A', 'x', (0, 11), ('A7',)),           # (0,1) -> (6,11): 11 does not divide c
        ('A', 'x', (-5, 6), ('A9',)),           # (-6,-5) -> (6,-1): 11 | c - 1, so c - 5 = 7 (mod 11)
        ('B', 'v', (-11, 0), ('B7', 'B8')),     # 11 does not divide c
        ('B', 'x', (0, -11), ('B4', 'B6')),     # (-1,0) -> (-11,-6): 11 does not divide c
        ('B', 'x', (5, -6), ('B8',)),           # (5,6) -> (1,-6): 11 | c + 1, so c + 5 = 4 (mod 11)
    }
    assert need11 == expected, need11 ^ expected
    return True

def check_chains(J=800, T=4):
    """Lemma 3.5 (a)-(d) as stated, for all multiples c = 105 j of 105 with j < J and 11 not dividing c,
    and for x = 11^t c with 1 <= t <= T."""
    for j in range(1, J):
        c = 105 * j
        if c % 11 == 0: continue
        for t in range(1, T + 1):
            x = 11 ** t * c
            assert cross((x, x - 1), (11 * x, 11 * x - 1)) and cross((x + 1, x), (11 * x + 1, 11 * x))    # (a)
            assert cross((x, x - 1), (c, c + 11)) and cross((x + 1, x), (c - 11, c))                        # (b)
        if (c - 1) % 11: assert cross((c - 2, c - 1), (11 * c, 11 * c - 1))                                 # (c)
        if (c + 1) % 11: assert cross((11 * c, 11 * c - 1), (c - 2, c + 1))
        if (c + 1) % 11: assert cross((c + 1, c + 2), (11 * c + 1, 11 * c))                                 # (d)
        if (c - 1) % 11: assert cross((11 * c + 1, 11 * c), (c - 1, c + 2))
    return True

# ------------------------------------------- the tables as printed in the paper
def parse_paper_tables(tex):
    """The rows of Tables 3.1 and 3.2, read from the LaTeX source of Section 3: for each row its name,
    the range of N and the condition (as Python expressions in N and c), and the list of the block."""
    safe = re.compile(r'[0-9cN+\-*()<>=!% ]+')
    def expr(e):
        e = re.sub(r'(\d)c', r'\1*c', e.replace(' ', '')).replace('c(', 'c*(')
        assert safe.fullmatch(e), e
        return e
    def math(cell):
        cell = cell.strip()
        assert cell == '' or (cell.startswith('$') and cell.endswith('$')), cell
        return cell.strip('$').strip()
    def rng(cell):
        return re.sub(r'(?<![<>=])=(?!=)', '==', expr(math(cell).replace('\\le', '<=').replace('\\ge', '>=')))
    def cond(cell):
        e = math(cell)
        if e == '': return 'True'
        m = re.fullmatch(r'11\\(n?)mid\s*(.+)', e)
        assert m, e
        return '(%s) %% 11 %s 0' % (expr(m.group(2)), '!=' if m.group(1) else '==')
    def items(cell):
        out = []
        for part in [q.strip() for q in math(cell).split('\\concat')]:
            if part == '[\\,]': continue
            if part in ('\\mathcal A', '\\mathcal B'): out.append('CH')
            elif part in ('\\mathcal A^{\\mathrm{rev}}', '\\mathcal B^{\\mathrm{rev}}'): out.append('CHrev')
            else:
                pairs = re.findall(r'\(([^(),]+),([^(),]+)\)', part)
                assert '[' + ','.join('(%s,%s)' % q for q in pairs) + ']' == part.replace(' ', ''), part
                out += [(expr(a), expr(b)) for a, b in pairs]
        return out
    rows = {'A': [], 'B': []}
    for line in tex.splitlines():
        m = re.match(r'^([AB])(\d)\s*&(.*)\\\\\s*$', line)
        if m:
            cells = m.group(3).split('&')
            assert len(cells) == 3, line
            rows[m.group(1)].append((m.group(1) + m.group(2), rng(cells[0]), cond(cells[1]), items(cells[2])))
    assert [r[0] for r in rows['A']] == sorted(A_ROWS) and [r[0] for r in rows['B']] == sorted(B_ROWS), rows
    return rows

def check_paper_tables(tex, S=60):
    """For every center with s < S and every even N >= 8 in windows around c, 11c and 121c: exactly one
    row of the printed table applies, it is the row that this script uses, and it gives the same block."""
    rows = parse_paper_tables(tex)
    ev = lambda e, **env: eval(e, {'__builtins__': {}}, env)
    for s in range(1, S):
        for tag in 'AB':
            c = 210 * s - 105 if tag == 'A' else 210 * s
            for base in (c, 11 * c, 121 * c):
                for N in range(base - 16, base + 18):
                    if N % 2 or N < 8: continue
                    hit = [r for r in rows[tag] if ev(r[1], N=N, c=c) and ev(r[2], N=N, c=c)]
                    assert len(hit) == 1, (tag, s, N, [h[0] for h in hit])
                    chain = (chain_A if tag == 'A' else chain_B)(N, c) if c % 11 else []
                    blk = []
                    for it in hit[0][3]:
                        if it == 'CH': blk += chain
                        elif it == 'CHrev': blk += chain[::-1]
                        else: blk.append((ev(it[0], c=c), ev(it[1], c=c)))
                    assert hit[0][0] == (block_A_case if tag == 'A' else block_B_case)(N, c), (tag, s, N)
                    assert blk == (block_A if tag == 'A' else block_B)(N, s)[0], (tag, s, N)
    return True

def check_lists(lo, hi):
    bad = [n for n in range(lo, hi + 1) if not is_valid_cross_list(L(n), n)]
    return bad

def special_ns():
    """Values of n near which the row of some transition block changes when the
    chains are non-empty: N = 2n close to 11c (s <= 12, which includes the first
    centers with 11 | c, 11 | c - 1 and 11 | c + 1), to 121c (s <= 3 and the
    centers 1365 and 2100, for which 11 | c - 1 and 11 | c + 1), and to 1331c
    (c = 105, 210)."""
    bases = []
    for s in range(1, 13):
        bases += [11 * (210 * s - 105), 11 * (210 * s)]
    for s in range(1, 4):
        bases += [121 * (210 * s - 105), 121 * (210 * s)]
    bases += [121 * 1365, 121 * 2100, 1331 * 105, 1331 * 210]
    out = set()
    for base in bases:
        for d in range(-12, 16):
            N = base + d
            if N % 2 == 0: out.add(N // 2)
    return sorted(out)

# ------------------------------------------------------------------- TeX
def fmt_off(o):
    def one(x): return 'c' if x == 0 else ('c%+d' % x)
    return '(%s,%s)' % (one(o[0]), one(o[1]))

def tex_period_table():
    """Table 3.3: what the regular steps emit, by k mod 35."""
    lines = []
    for r in range(35):
        k = r if r else 35
        if r == 18: a = r'$\mathcal S_A$'
        elif r == 19: a = '---'
        elif r == 17: a = r'$\beta_k$'
        elif in_W(k): a = r'$\beta_k,\ \alpha_k$'
        elif in_J(k) and not in_W(k + 1): a = r'$\beta_k,\ \alpha_{k+1}$'
        else: a = r'$\beta_k$'
        if r == 0: b = r'$\mathcal S_B$'
        elif r == 34: b = '---'
        elif r == 33: b = r'$\gamma_k$'
        elif (not in_W(k + 1)) and (not in_J(k)): b = r'$\alpha_{k+1},\ \gamma_k$'
        else: b = r'$\gamma_k$'
        lines.append((r, a, b))
    return lines

def main(argv):
    if '--show' in argv:
        n = int(argv[argv.index('--show') + 1]); print(L(n)); return 0
    hi = int(argv[argv.index('--max') + 1]) if '--max' in argv else 3000
    results = []
    def report(text, value):
        results.append(value is True)
        print(text, value)
    report('the sets W and J agree with their description by congruences:', check_residues())
    report('Lemma 3.4 (regular seams), k < 5000:', check_seams())
    report('the facts (R1)-(R5):', check_routing())
    report('hypotheses of Lemma 3.3 for all pairs and consecutive pairs of the blocks (Appendix A):', check_blocks())
    report('Lemma 3.6(a)-(c) without chains, tested directly, s < 400:', check_blocks_directly())
    report('Lemma 3.6(d),(e) and the size of the entries, s < 400:', check_block_contents())
    report('Lemma 3.5 (chains), c < 84000, t <= 4:', check_chains())
    paper = argv[argv.index('--paper') + 1] if '--paper' in argv else \
        os.path.join(HERE, '..', '..', 'sections', 'ladders.tex')
    if os.path.exists(paper):
        with open(paper, encoding='utf-8') as fh:
            report('Tables 3.1 and 3.2 as printed in the paper define the blocks used here (s < 60):',
                   check_paper_tables(fh.read()))
    elif '--paper' in argv:
        report('Tables 3.1 and 3.2 as printed in the paper: file not found: ' + paper, False)
    else:
        print('Tables 3.1 and 3.2 as printed in the paper: not compared (LaTeX source not found; see --paper)')
    bad = check_lists(1, hi)
    print('the lists of Theorem 3.8 (n <= 3) and L(n) (4 <= n <= %d) are valid cross lists: %s' % (hi, not bad), bad[:5])
    sp = [n for n in special_ns() if n > hi]
    bad2 = [n for n in sp if not is_valid_cross_list(L(n), n)]
    print('L(n) is a valid cross list at %d further values of n near which the chains change (n up to %d): %s'
          % (len(sp), max(sp) if sp else hi, not bad2), bad2[:5])
    if '--tex' in argv:
        d = argv[argv.index('--tex') + 1]
        with open(os.path.join(d, 'gen-ladder-period.tex'), 'w') as f:
            rows = tex_period_table()
            half = 18
            for i in range(half):
                left = rows[i]
                right = rows[i + half] if i + half < 35 else None
                cells = ['$%d$' % left[0], left[1], left[2]]
                cells += (['$%d$' % right[0], right[1], right[2]] if right else ['', '', ''])
                f.write(' & '.join(cells) + r' \\' + '\n')
        for tag in 'AB':
            vert, adj = block_adjacencies(tag)
            def cmp(x, y):
                mark = r'^{\dagger}' if abs(x - y) == 11 else ''
                return r'$\{%d,%d\}%s$' % (x, y, mark)
            with open(os.path.join(d, 'gen-ladder-adj%s.tex' % tag), 'w') as f:
                for (p, q), names in adj.items():
                    f.write(r'$%s\to%s$ & %s, %s & %s \\' % (
                        fmt_off(p), fmt_off(q), cmp(p[0], q[1]), cmp(p[1], q[0]), ', '.join(names)) + '\n')
            with open(os.path.join(d, 'gen-ladder-vert%s.tex' % tag), 'w') as f:
                items = [(o, names) for o, names in vert.items() if abs(o[0] - o[1]) != 1]
                f.write(', '.join(r'$%s$%s' % (fmt_off(o), r'$^{\dagger}$' if abs(o[0] - o[1]) == 11 else '')
                                  for o, _ in items) + '%\n')
            print('wrote adjacency tables for S_%s: %d consecutive pairs, %d non-domino pairs'
                  % (tag, len(adj), len([o for o in vert if abs(o[0] - o[1]) != 1])))
        print('wrote', os.path.join(d, 'gen-ladder-period.tex'))
    return 0 if (all(results) and not bad and not bad2) else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
