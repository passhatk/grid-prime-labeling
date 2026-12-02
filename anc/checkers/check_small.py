#!/usr/bin/env python3
"""Small grids (3 <= m <= n, mn < 25000): Section 4, checked independently of Lean.

There are 91,088 such pairs (m, n).  For each of them except (4, 5) and
(11, 11) the script produces a Hamiltonian path (v_0, ..., v_{n-1}) of the
graph Gamma_m on {0, ..., n-1} (or of Gamma_n on {0, ..., m-1}), i.e. an
ordering in which (v_j + v_{j+1} + 1) m + 1 is prime for all j, and verifies
it directly; by Theorem 4.2 this gives a prime labeling.  The paths are
obtained as in the proof of Theorem 4.7:

  * for the 2,551 pairs that data/small_grid_certificates.json lists with a
    rule: from that rule (rules 1-6 of Proposition 4.6, possibly applied to
    the transposed grid) and the parameters stored there, by the formulas in
    the proofs of Lemmas 4.3 and 4.5;
  * for the 88,498 pairs that the file does not list: by rule 1 applied to
    (m, n), with parameters (a, b) found by search;
  * for 37 pairs: the file contains the path itself (Table B.2).

For (4, 5) and (11, 11) there is no such path; the file contains a prime
labeling (Table B.1), which is checked edge by edge.

In addition
  * the labeling f of Theorem 4.2 is built and checked edge by edge for every
    pair with mn <= --full (default 2500) and for the 37 explicit paths;
  * the statements of Remark 4.8 are verified: by exhaustive search over all
    parameters, none of the six rules applies to any of the 39 pairs without
    a rule, in either orientation; Gamma has no Hamiltonian path for (4, 5)
    and (11, 11) in either orientation; and the number of pairs to which
    rule 1 applies is counted.

The split of the pairs among the rules is that of the formal proof: several
rules may apply to the same pair.

usage: check_small.py [--data FILE] [--full BOUND] [--tex DIR]
Only the Python standard library is used.
"""
import json
import os
import sys
from math import gcd

if not __debug__:
    sys.exit('Do not run this script with the option -O.')

LIMIT = 25000
HERE = os.path.dirname(os.path.abspath(__file__))

# primes below 2 * 25000 + 2 by the sieve of Eratosthenes
SIEVE = bytearray([1]) * (2 * LIMIT + 2)
SIEVE[0] = SIEVE[1] = 0
for i in range(2, int((2 * LIMIT + 2) ** 0.5) + 1):
    if SIEVE[i]:
        SIEVE[i * i::i] = bytearray(len(SIEVE[i * i::i]))

def linked(m, u, v):
    """Adjacency in Gamma_m."""
    return u != v and SIEVE[(u + v + 1) * m + 1] == 1

def is_ham_path(m, path, n):
    if len(path) != n or sorted(path) != list(range(n)): return False
    return all(SIEVE[(path[j] + path[j + 1] + 1) * m + 1] for j in range(n - 1))

# ------------------------------------------------------------ constructions
def cond_E(m, s, k, c):
    """The condition of Lemma 4.3 on one parameter c."""
    if c == 0: return SIEVE[(2 * s + 2 * k) * m + 1] == 1
    return SIEVE[(2 * s + 2 * c) * m + 1] == 1 and SIEVE[(2 * s + 2 * k + 2 * c) * m + 1] == 1

def hyp_E(m, s, k, a, b):
    """Hypothesis E(m; s, k; a, b) of Section 4."""
    if k == 1: return SIEVE[(2 * s + 2) * m + 1] == 1
    return k >= 2 and 0 <= a < b < k and gcd(b - a, k) == 1 and cond_E(m, s, k, a) and cond_E(m, s, k, b)

def even_cycle(s, k, a, b):
    """The cyclic order of Lemma 4.3 on {s, ..., s + 2k - 1}."""
    if k == 1: return [s, s + 1]
    out, y = [], 0
    for j in range(2 * k):
        out.append(s + y)
        c = a if j % 2 == 0 else b
        y = (2 * c - 1 - y) % (2 * k)
    assert y == 0
    return out

def path_ending_at(cyc, x):
    i = cyc.index(x)
    return cyc[i + 1:] + cyc[:i + 1]

def path_starting_at(cyc, x):
    i = cyc.index(x)
    return cyc[i:] + cyc[:i]

def deleted_cycle_path(s, k, a, b):
    """Corollary 4.4(b): the cycle with its largest element removed."""
    cyc = even_cycle(s, k, a, b)
    i = cyc.index(s + 2 * k - 1)
    p = cyc[i + 1:] + cyc[:i]
    assert {p[0], p[-1]} == {s + 2 * a, s + 2 * b}
    return p

def V(n, c):
    return (c - 1) // 2 if c % 2 == 1 else (n + c - 1) // 2

def hyp_O(m, n, a, b):
    """Hypothesis of Lemma 4.5."""
    def ok(c):
        if c == 0: return SIEVE[n * m + 1] == 1
        return SIEVE[c * m + 1] == 1 and SIEVE[(n + c) * m + 1] == 1
    return n % 2 == 1 and n >= 3 and 0 <= a < b < n and gcd(b - a, n) == 1 and ok(a) and ok(b)

def odd_path(n, a, b):
    """The path of Lemma 4.5 from V(n, a) to V(n, b)."""
    v0, d = V(n, a), b - a
    out = []
    for j in range(n):
        t = j // 2
        out.append((v0 - t * d) % n if j % 2 == 0 else (v0 + (t + 1) * d) % n)
    assert out[0] == V(n, a) and out[-1] == V(n, b)
    return out

def build(m, n, c):
    """Hamiltonian path of Gamma_m on {0..n-1} from a certificate c for (m, n); None if the hypotheses fail."""
    rule = c['rule']
    if rule == 1:
        k = (n + 1) // 2
        if not (k >= 2 and hyp_E(m, 0, k, c['a'], c['b'])): return None
        return even_cycle(0, k, c['a'], c['b']) if n == 2 * k else deleted_cycle_path(0, k, c['a'], c['b'])
    if rule == 2:
        if not hyp_O(m, n, c['a'], c['b']): return None
        return odd_path(n, c['a'], c['b'])
    if rule == 3:
        if not (n % 2 == 0 and n >= 4 and hyp_O(m, n - 1, c['a'], c['b'])): return None
        p = odd_path(n - 1, c['a'], c['b'])
        if SIEVE[(p[-1] + n) * m + 1]: return p + [n - 1]
        if SIEVE[(p[0] + n) * m + 1]: return p[::-1] + [n - 1]
        return None
    if rule == 4:
        k = (n - 1) // 2
        u = c['u']
        if not (n % 2 == 1 and n >= 3 and 0 <= u <= n - 2 and hyp_E(m, 0, k, c['a'], c['b'])
                and SIEVE[(u + n) * m + 1]): return None
        return path_ending_at(even_cycle(0, k, c['a'], c['b']), u) + [n - 1]
    if rule == 5:
        w, u, v = c['w'], c['u'], c['v']
        k2 = n // 2 - w
        if not (n % 2 == 0 and n >= 4 and 1 <= w < n // 2 and 0 <= u < 2 * w <= v < n
                and hyp_E(m, 0, w, c['a'], c['b']) and hyp_E(m, 2 * w, k2, c['a2'], c['b2'])
                and SIEVE[(u + v + 1) * m + 1]): return None
        return (path_ending_at(even_cycle(0, w, c['a'], c['b']), u)
                + path_starting_at(even_cycle(2 * w, k2, c['a2'], c['b2']), v))
    if rule == 6:
        w, u, v = c['w'], c['u'], c['v']
        z = (n - 2 * w + 1) // 2
        if not (n % 2 == 1 and n >= 5 and 1 <= w and z >= 2 and 0 <= u < 2 * w
                and v in (2 * w + 2 * c['a2'], 2 * w + 2 * c['b2'])
                and hyp_E(m, 0, w, c['a'], c['b']) and hyp_E(m, 2 * w, z, c['a2'], c['b2'])
                and SIEVE[(u + v + 1) * m + 1]): return None
        q = deleted_cycle_path(2 * w, z, c['a2'], c['b2'])
        if q[0] != v: q = q[::-1]
        return path_ending_at(even_cycle(0, w, c['a'], c['b']), u) + q
    raise ValueError(rule)

def search_rule1(m, n):
    """Parameters (a, b) for rule 1 on (m, n), or None."""
    k = (n + 1) // 2
    good = [c for c in range(k) if cond_E(m, 0, k, c)]
    for i, a in enumerate(good):
        for b in good[i + 1:]:
            if gcd(b - a, k) == 1: return a, b
    return None

# ------------------------------------------------------------ Remark 4.8
def E_pairs(m, s, k):
    """All (a, b) for which E(m; s, k; a, b) holds; for k = 1 the list [(0, 0)] means that it holds."""
    if k < 1: return []
    if k == 1: return [(0, 0)] if hyp_E(m, s, 1, 0, 0) else []
    good = [c for c in range(k) if cond_E(m, s, k, c)]
    return [(a, b) for i, a in enumerate(good) for b in good[i + 1:] if gcd(b - a, k) == 1]

def O_pairs(m, n):
    """All (a, b) for which O(m; n; a, b) holds."""
    if n < 3 or n % 2 == 0: return []
    return [(a, b) for a in range(n) for b in range(a + 1, n) if hyp_O(m, n, a, b)]

def applicable_rules(m, n):
    """The rules of Proposition 4.6 that apply to Gamma_m on {0, ..., n-1}, for n >= 3,
    found by exhaustive search over all values of the parameters a, b, a', b', u, v, w."""
    out = []
    if E_pairs(m, 0, (n + 1) // 2): out.append(1)
    if n % 2 == 1 and O_pairs(m, n): out.append(2)
    if n % 2 == 0 and any(SIEVE[(V(n - 1, c) + n) * m + 1] for ab in O_pairs(m, n - 1) for c in ab):
        out.append(3)
    if n % 2 == 1 and E_pairs(m, 0, (n - 1) // 2) and any(SIEVE[(u + n) * m + 1] for u in range(n - 1)):
        out.append(4)
    if n % 2 == 0 and any(E_pairs(m, 0, w) and E_pairs(m, 2 * w, n // 2 - w)
                          and any(SIEVE[(u + v + 1) * m + 1] for u in range(2 * w) for v in range(2 * w, n))
                          for w in range(1, n // 2)):
        out.append(5)
    if n % 2 == 1:
        def rule6(w):
            k2 = (n + 1) // 2 - w
            return k2 >= 2 and E_pairs(m, 0, w) and any(
                SIEVE[(u + v + 1) * m + 1] for ab in E_pairs(m, 2 * w, k2)
                for v in (2 * w + 2 * ab[0], 2 * w + 2 * ab[1]) for u in range(2 * w))
        if any(rule6(w) for w in range(1, (n + 1) // 2)): out.append(6)
    return out

def has_ham_path(m, n):
    """Is there a Hamiltonian path of Gamma_m on {0, ..., n-1}?  (Backtracking; used for n <= 11.)"""
    adj = [[v for v in range(n) if linked(m, u, v)] for u in range(n)]
    def extend(path, seen):
        if len(path) == n: return True
        for v in adj[path[-1]]:
            if v not in seen:
                seen.add(v); path.append(v)
                if extend(path, seen): return True
                path.pop(); seen.discard(v)
        return False
    return any(extend([v0], {v0}) for v0 in range(n))

def check_remark(certs):
    """The statements of Remark 4.8."""
    witness = sorted(k for k, c in certs.items() if c['rule'] == 'witness')
    no_rule = len(witness) == 39 and all(not applicable_rules(m, n) and not applicable_rules(n, m)
                                         for m, n in witness)
    # control: for the listed pairs with at most 80 columns, the same search finds the recorded rule
    small = [((c['n'], c['m']) if c['transposed'] else (c['m'], c['n']), c['rule'])
             for c in certs.values() if c['rule'] != 'witness']
    small = [(mn, r) for mn, r in small if mn[1] <= 80]
    recorded = len(small) > 0 and all(r in applicable_rules(*mn) for mn, r in small)
    no_path = not (has_ham_path(4, 5) or has_ham_path(5, 4) or has_ham_path(11, 11))
    nb = lambda m, n, u: [v for v in range(n) if linked(m, u, v)]
    facts = ([nb(4, 5, u) for u in range(5)] == [[2, 3], [2], [0, 1, 4], [0], [2]]
             and [(u, v) for u in range(4) for v in nb(5, 4, u) if u < v] == [(0, 1), (2, 3)]
             and nb(11, 11, 8) == [9] and nb(11, 11, 9) == [8])
    return no_rule, recorded, no_path, facts

# ------------------------------------------------------------ labelings
def snake_labeling(m, n, path):
    """Theorem 4.2: f(i, j) = v_j m + z(i, j) + 1."""
    return [[path[j] * m + (i if j % 2 == 0 else m - 1 - i) + 1 for j in range(n)] for i in range(m)]

def is_prime_labeling(f, m, n):
    flat = sorted(x for row in f for x in row)
    if flat != list(range(1, m * n + 1)): return False
    for i in range(m):
        for j in range(n):
            if j + 1 < n and gcd(f[i][j], f[i][j + 1]) != 1: return False
            if i + 1 < m and gcd(f[i][j], f[i + 1][j]) != 1: return False
    return True

def transpose(f):
    return [list(r) for r in zip(*f)]

def main(argv):
    data_file = argv[argv.index('--data') + 1] if '--data' in argv else \
        os.path.join(HERE, '..', 'data', 'small_grid_certificates.json')
    full = int(argv[argv.index('--full') + 1]) if '--full' in argv else 2500
    data = json.load(open(data_file))
    certs = {(c['m'], c['n']): c for c in data['certificates']}
    paths = {(p['m'], p['n']): p for p in data['paths']}
    grids = {(g['m'], g['n']): g for g in data['grids']}
    counts, failures, total, labelings = {}, [], 0, 0
    rule1_direct = rule1_any = 0

    def bump(key):
        counts[key] = counts.get(key, 0) + 1

    for m in range(3, 159):
        for n in range(m, (LIMIT - 1) // m + 1):
            total += 1
            c = certs.get((m, n))
            f = None
            ab = search_rule1(m, n)
            rule1_direct += ab is not None
            rule1_any += ab is not None or search_rule1(n, m) is not None
            if c is None:
                p = build(m, n, {'rule': 1, 'a': ab[0], 'b': ab[1]}) if ab else None
                ok = p is not None and is_ham_path(m, p, n)
                bump(('rule 1', 'direct'))
                if ok and m * n <= full: f = snake_labeling(m, n, p)
            elif c['rule'] == 'witness':
                if (m, n) in grids:
                    f = grids[(m, n)]['labels']
                    ok = is_prime_labeling(f, m, n)
                    f = None
                    bump(('explicit labeling', 'direct'))
                else:
                    w = paths[(m, n)]
                    ok = ((w['rows'], w['cols']) == ((n, m) if w['transposed'] else (m, n))
                          and is_ham_path(w['rows'], w['path'], w['cols']))
                    g = snake_labeling(w['rows'], w['cols'], w['path']) if ok else None
                    ok = ok and is_prime_labeling(g, w['rows'], w['cols'])
                    labelings += 1
                    bump(('explicit path', 'transposed' if w['transposed'] else 'direct'))
            else:
                mm, nn = (n, m) if c['transposed'] else (m, n)
                p = build(mm, nn, c)
                ok = p is not None and is_ham_path(mm, p, nn)
                bump(('rule %d' % c['rule'], 'transposed' if c['transposed'] else 'direct'))
                if ok and m * n <= full:
                    f = snake_labeling(mm, nn, p)
                    if c['transposed']: f = transpose(f)
            if ok and f is not None:
                labelings += 1
                ok = is_prime_labeling(f, m, n)
            if not ok: failures.append((m, n))
    print('pairs (m, n) with 3 <= m <= n and mn < 25000:', total)
    for key in sorted(counts): print('  %-18s %-10s %6d' % (key[0], key[1], counts[key]))
    n_grids = counts.get(('explicit labeling', 'direct'), 0)
    print('rule 1 applies to (m, n) for %d pairs, and to (m, n) or (n, m) for %d pairs' % (rule1_direct, rule1_any))
    no_rule, recorded, no_path, facts = check_remark(certs)
    print('Remark 4.8: no rule applies to the 39 pairs without a rule, in either orientation:', no_rule)
    print('            (control: the same search finds the recorded rule for the listed pairs with at most 80 columns: %s)' % recorded)
    print('Remark 4.8: no Hamiltonian path for (4,5) and (11,11), in either orientation:', no_path and facts)
    print('labelings built and verified edge by edge (mn <= %d, and the %d explicit paths): %d'
          % (full, len(paths), labelings))
    print('Hamiltonian paths verified for %d pairs, explicit labelings for %d pairs:' % (total - n_grids, n_grids),
          not failures, failures[:10])
    assert data['rule1_direct_pairs'] == counts[('rule 1', 'direct')]
    remark_ok = no_rule and recorded and no_path and facts
    if '--tex' in argv:
        d = argv[argv.index('--tex') + 1]
        with open(os.path.join(d, 'gen-small-counts.tex'), 'w') as fh:
            names = [('rule 1', 'Rule 1'), ('rule 2', 'Rule 2'), ('rule 3', 'Rule 3'), ('rule 4', 'Rule 4'),
                     ('rule 5', 'Rule 5'), ('rule 6', 'Rule 6'), ('explicit path', 'Explicit path (Table~\\ref{tab:paths})'),
                     ('explicit labeling', 'Explicit labeling (Table~\\ref{tab:grids})')]
            tot_d = tot_t = 0
            for key, label in names:
                dd, tt = counts.get((key, 'direct'), 0), counts.get((key, 'transposed'), 0)
                tot_d += dd; tot_t += tt
                fh.write('%s & $%s$ & $%s$ & $%s$ \\\\\n' % (label, f'{dd:,}'.replace(',', '{,}'),
                                                              f'{tt:,}'.replace(',', '{,}'), f'{dd + tt:,}'.replace(',', '{,}')))
            fh.write('\\midrule\nTotal & $%s$ & $%s$ & $%s$ \\\\\n' % (f'{tot_d:,}'.replace(',', '{,}'),
                     f'{tot_t:,}'.replace(',', '{,}'), f'{tot_d + tot_t:,}'.replace(',', '{,}')))
        with open(os.path.join(d, 'gen-small-paths.tex'), 'w') as fh:
            for p in sorted(data['paths'], key=lambda q: (q['m'], q['n'])):
                tag = '$(%d,%d)$%s' % (p['m'], p['n'], '$^{\\top}$' if p['transposed'] else '')
                fh.write('%s & %s \\\\\n' % (tag, ', '.join(str(x) for x in p['path'])))
        for g in data['grids']:
            with open(os.path.join(d, 'gen-small-grid-%dx%d.tex' % (g['m'], g['n'])), 'w') as fh:
                for row in g['labels']:
                    fh.write(' & '.join('$%d$' % x for x in row) + ' \\\\\n')
        print('wrote TeX tables to', d)
    return 0 if (not failures and remark_ok) else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
