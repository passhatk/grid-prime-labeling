#!/usr/bin/env python3
"""Large grids (mn >= 10^25): the numerical inequalities of Section 6.

Section 6 of the paper is a proof in the ordinary sense; it contains no
computer search.  It does, however, use a number of explicit numerical
inequalities.  This script re-computes them, in the order in which they occur
in the text:

  * the two finite products over the 21 primes 11 <= q <= 97 in the proof of
    the sixteenth-moment lemma, in exact rational arithmetic;
  * all other inequalities with 60-digit decimal arithmetic (each of them holds
    with a margin that is many orders of magnitude larger than the precision).

An inequality that depends on N is evaluated at the threshold N = 10^25, and
for the constants that the text uses to extend it to all N >= 10^25.  That it
then holds for all larger N is part of the proofs in the paper, not of this
script.  For the inequalities (i)-(v) of the lemma on numerical inequalities
the script also evaluates both sides directly for N = 10^k, 25 <= k <= 3000;
this is a plausibility check only.

usage: check_large.py
Only the Python standard library is used.
"""
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 60
FAIL = []


def check(name, cond, detail=''):
    print(('ok    ' if cond else 'FAIL  ') + name + (('   [' + detail + ']') if detail else ''))
    if not cond:
        FAIL.append(name)


def fmt(x, n=9):
    return format(float(x), '.%dg' % n)


def primes_between(a, b):
    return [q for q in range(a, b + 1) if q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))]


def isqrt_floor(q):
    r = int(q ** 0.5)
    while r * r > q:
        r -= 1
    while (r + 1) * (r + 1) <= q:
        r += 1
    return r


def main():
    ln2 = D(2).ln()
    ln10 = D(10).ln()
    N = D(10) ** 25
    L = 25 * ln10                      # log N at the threshold
    sqrtN = N.sqrt()
    e = D(1).exp()

    print('--- Section 6, preliminaries and the lemma on reserves')
    check('log N >= 25 log 10 > 57.56', L > D('57.56'), fmt(L, 12))
    check('N^(3/8) >= 1e9, i.e. N^3 >= 1e72  (so 8 N^(5/8) <= 1e-8 N)', N ** 3 >= D(10) ** 72)
    check('sqrt(N) log N <= 1e-8 N at N = 1e25', sqrtN * L <= D('1e-8') * N)
    check('0.693 < log 2 < 0.6932', D('0.693') < ln2 < D('0.6932'))
    check('30/0.6932 >= 43.27 and 43.27 L - 30 >= 40 L', D(30) / D('0.6932') >= D('43.27') and D('3.27') * L >= 30)
    check('30/0.693 <= 43.3', D(30) / D('0.693') <= D('43.3'))
    check('N/(40 log N) <= N/14', 40 * L >= 14)
    check('(1/43.3 - 1/45) N >= log N', (1 / D('43.3') - 1 / D(45)) * N >= L)
    check('45 * 8 = 360', 45 * 8 == 360)
    check('1e9/360 >= 80 + 4000  (so N^(7/8)/360 >= 80 sqrt(N) + 4000)', D(10) ** 9 / 360 >= 80 + 4000)
    n78 = (N.ln() * D(7) / 8).exp()    # N^(7/8)
    check('N^(7/8)/360 >= 80 sqrt(N) + 4000 at N = 1e25', n78 / 360 >= 80 * sqrtN + 4000)
    z = D(10) ** 24
    check('log(z+1) <= 0.003 z for z = 1e24, and log 2 - 0.003 >= 0.69',
          (z + 1).ln() <= D('0.003') * z and ln2 - D('0.003') >= D('0.69'))
    check('(N-1)/2 >= 1e24', (N - 1) / 2 >= z)
    check('0.69 (N-1)/(2 log N) - sqrt(N) >= 0.3 N/log N', D('0.69') * (N - 1) / (2 * L) - sqrtN >= D('0.3') * N / L)
    check('log 8 <= 2.08 <= 0.037 log N', D(8).ln() <= D('2.08') <= D('0.037') * L)
    check('0.6932/(2*0.963) <= 0.36', D('0.6932') / (2 * D('0.963')) <= D('0.36'))
    check('(0.69 - 0.36) N/log N - sqrt(N) >= 0.3 N/log N', D('0.33') * N / L - sqrtN >= D('0.3') * N / L)
    check('0.3 > 1/40', D('0.3') > D(1) / 40)

    print('--- classes, reduced classes and strips')
    nC0 = 48 * N / 210
    W_max = N / (40 * 57)
    check('n_C - 48 - N/(40*57) >= n_C/1.003 for the mask 0', nC0 - 48 - W_max >= nC0 / D('1.003'))
    check('N/210 - 48 >= (N/210)/1.003', N / 210 - 48 >= N / 210 / D('1.003'))
    check('210 * 1.003 <= 211', 210 * D('1.003') <= 211)
    check('4 sqrt(N) <= 1e-6 N', 4 * sqrtN <= D('1e-6') * N)
    check('1/211 - 1e-6 >= 1/220', D(1) / 211 - D('1e-6') >= D(1) / 220)
    check('1e-6 <= 0.001/220', D('1e-6') <= D('0.001') / 220)

    print('--- the lemma on sets of primes with product at most N^4')
    check('4/log 11 <= 1.67', 4 / D(11).ln() <= D('1.67'))
    check('3 * 1.67 = 5.01', 3 * D('1.67') == D('5.01'))
    check('5.01/8 < 11/10 and 13/8 < 2', D('5.01') / 8 < D('1.1') and D(13) / 8 < 2)
    check('1/(1 - 1/11) = 11/10', F(1) / (1 - F(1, 11)) == F(11, 10))

    print('--- the lemma on numerical inequalities, as proved in the paper')
    u0 = (D('27.5') * ln10 + 2).ln()
    ulo, uhi = D('4.1793'), D('4.1794')
    check('4.1793 < u_0 = log(27.5 log 10 + 2) < 4.1794', ulo < u0 < uhi, fmt(u0, 12))
    check('0.04 log N >= 2  (so x_N <= 1.14 log N)', D('0.04') * L >= 2)
    check('(i): 4.1793/3 > 1.393', ulo / 3 > D('1.393'))
    check('(i): 6 log 2 - 11/10 > 3.058', 6 * ln2 - D('1.1') > D('3.058'))
    v = (-(D('3.058') * D('1.393'))).exp() / 2
    check('(i): (1/2) exp(-3.058*1.393) < 0.0071 <= 0.00741', v < D('0.0071') <= D('0.00741'), fmt(v))
    check('(iii), (iv): 1.14^(11/30) <= 1.05', (D('1.14').ln() * 11 / 30).exp() <= D('1.05'))
    check('(iii), (iv): 57^(19/30) > 12', (D(57).ln() * 19 / 30).exp() > 12)
    check('(iii), (iv): 1.05/12 <= 0.09', D('1.05') / 12 <= D('0.09'))
    c3 = D('0.01545') * 48 / 210 * 40
    check('(iii): 0.01545*(48/210)*40 > 0.14 >= 0.09', c3 > D('0.14') >= D('0.09'), fmt(c3))
    check('(iv): N/log N >= 1e23 at N = 1e25, and 0.09*3*211*1000 < 1e5',
          N / L >= D(10) ** 23 and D('0.09') * 3 * 211 * 1000 < D(10) ** 5)
    check('(v): 1.14/e <= 0.42', D('1.14') / e <= D('0.42'))
    check('(v): 0.84 log N + 3 <= 1.67 log N', D('0.84') * L + 3 <= D('1.67') * L)
    check('(ii): 2*4.1793 + 3 > 11.35', 2 * ulo + 3 > D('11.35'))
    check('(ii): 1.67 e/(1.1*11.35) <= 0.364 and log 0.364 <= -1.01',
          D('1.67') * e / (D('1.1') * D('11.35')) <= D('0.364') and D('0.364').ln() <= D('-1.01'))
    check('(ii): 48*210*500 = 5.04e6', 48 * 210 * 500 == 5040000)
    check("(ii): F''(u) > 0 for u >= 4: e^4/1.1 > 4", e ** 4 / D('1.1') > 4)
    check("(ii): F'(4) > 49 - 18: e^4/1.1 > 49 and 16 + 11/30 + 0.98 + 1/6 < 18",
          e ** 4 / D('1.1') > 49 and 16 + D(11) / 30 + D('0.98') + D(1) / 6 < 18)
    check('(ii): 25 log 10 > 57.56', L > D('57.56'))
    t1 = (2 * uhi + 3) * (uhi - D('1.01'))
    check('(ii): (2*4.1794+3)(4.1794-1.01) <= 36.01', t1 <= D('36.01'), fmt(t1, 10))
    check('(ii): log(2*4.1794+4) <= 2.515', (2 * uhi + 4).ln() <= D('2.515'))
    check('(ii): (11/30)*4.1794 <= 1.533', D(11) / 30 * uhi <= D('1.533'))
    check('(ii): log(5.04e6) <= 15.433', D(5040000).ln() <= D('15.433'))
    check('(ii): 57.56 - 36.01 - 2.515 - 1.533 - 15.433 > 2', D('57.56') - D('36.01') - D('2.515') - D('1.533') - D('15.433') > 2)

    def F_of(u):
        return ((u.exp() - 2) / D('1.1') - (2 * u + 3) * (u - D('1.01')) - (2 * u + 4).ln()
                - D(11) / 30 * u - D(5040000).ln())
    check('(ii): F(u_0) > 2, evaluated directly', F_of(u0) > 2, fmt(F_of(u0), 8))

    print('--- the same lemma, both sides evaluated directly for N = 10^k')

    def margins(k):
        # For N = 10^k: r_N, gamma_N and, for each of the inequalities (i)-(v),
        # the ratio right-hand side / left-hand side (its logarithm for (ii), (iv)).
        Lk = k * ln10
        x = D('1.1') * Lk + 2
        s = x.ln() / 3
        gamma = (-(D(11) / 10) * s).exp()
        r = int((3 * s).to_integral_value(rounding='ROUND_FLOOR')) + 2
        t = 2 * r - 1
        logN210 = Lk - D(210).ln()
        m1 = (D('0.00741') * gamma) / (D(2) ** (1 - 2 * r))
        lhs2 = D(96 * r).ln() + t * (D('1.67') * e * Lk / t).ln()
        m2 = (D('0.002') * gamma).ln() + logN210 - lhs2
        m3 = (D('0.01545') * gamma * 48 / 210) * (40 * Lk)
        m4 = (D('0.001') * gamma).ln() + Lk - D(211).ln() - D(3).ln()
        m5 = min((2 * x.ln() + 3) / t, D('1.67') * Lk / (2 * x.ln() + 3))
        return r, gamma, (('i', m1, 1), ('ii', m2, 0), ('iii', m3, 1), ('iv', m4, 0), ('v', m5, 1))

    worst = {}
    okdirect = True
    for k in range(25, 3001):
        r, gamma, ms = margins(k)
        for key, val, thr in ms:
            if val < thr:
                okdirect = False
            if key not in worst or val < worst[key][0]:
                worst[key] = (val, k)
        if k == 25:
            first = (r, None, gamma)
    check('(i)-(v) hold for N = 10^k, 25 <= k <= 3000', okdirect,
          'at k=25: r_N=%d, gamma_N=%s; smallest ratio in (i): %s at k=%d; in (iii): %s at k=%d; smallest log-ratio in (ii): %s at k=%d'
          % (first[0], fmt(first[2], 6), fmt(worst['i'][0], 6), worst['i'][1], fmt(worst['iii'][0], 6), worst['iii'][1],
             fmt(worst['ii'][0], 6), worst['ii'][1]))

    print('--- the truncated sieve')
    check('j > 6 s implies j/e >= 2 s: 6 > 2e', 6 > 2 * e)
    check('1 - 0.00741 - 0.002 - 0.01545 = 0.97514', D(1) - D('0.00741') - D('0.002') - D('0.01545') == D('0.97514'))
    check('0.97514 - 0.975 = 0.00014 and 0.00014 N/210 > 0.975*48',
          D('0.97514') - D('0.975') == D('0.00014') and D('0.00014') * N / 210 > D('0.975') * 48)

    print('--- the sixteenth moment')
    check('16*101/85 <= 20', F(16 * 101, 85) <= 20)
    check('20/(2*99) = 10/99', F(20, 2 * 99) == F(10, 99))
    check('20/sqrt(99) < 2.02', 20 / D(99).sqrt() < D('2.02'))
    qs = primes_between(11, 97)
    check('there are 21 primes q with 11 <= q <= 97', len(qs) == 21)
    P1 = F(1)
    P2 = F(1)
    for q in qs:
        g = F(q, q - 1) ** 16 - 1
        P1 *= 1 + g / q
        P2 *= 1 + g / isqrt_floor(q)
    check('prod_{11<=q<=97} (1 + g(q)/q) = 2.2298... < 2.23   (exact)',
          F(22298, 10000) <= P1 < F(22299, 10000) and P1 < F(223, 100), fmt(P1, 10))
    check('prod_{11<=q<=97} (1 + g(q)/floor(sqrt q)) = 24.035... < 26   (exact)',
          F(24035, 1000) <= P2 < F(24036, 1000) and P2 < 26, fmt(P2, 10))
    check('2.23 exp(10/99) < 2.47 <= 2.5', D('2.23') * (D(10) / 99).exp() < D('2.47') <= D('2.5'))
    check('26 exp(2.02) < 200 <= 1000', 26 * D('2.02').exp() < 200 <= 1000)
    check('48e3 sqrt(N) <= 0.01 N/210', 48000 * sqrtN <= D('0.01') * N / 210)
    check('2.5 + 0.01 = 2.51 and 2.51 * 1.003 <= 2.52', D('2.5') + D('0.01') == D('2.51') and D('2.51') * D('1.003') <= D('2.52'))

    print('--- dense sets, random bijections, existence of a good bijection')
    check('2.52 - 1 = 1.52 and 1 + 1.52*1.001 <= 2.53', D('2.52') - 1 == D('1.52') and 1 + D('1.52') * D('1.001') <= D('2.53'))
    check('2.53 < 8 * 0.975^4', D('2.53') < 8 * D('0.975') ** 4, fmt(8 * D('0.975') ** 4))
    check('0.975 - 0.001 = 0.974', D('0.975') - D('0.001') == D('0.974'))
    check('4 + 4*(100/19) <= 26', 4 + F(400, 19) <= 26)
    check('1600/(10/9) = 1440 and 1440*100 = 144000', F(1600) / F(10, 9) == 1440 and 1440 * 100 == 144000)
    check('8*144000*26 <= 3e7', 8 * 144000 * 26 <= 3 * 10 ** 7)
    check('3e7*220*45^2*64 < 1e15', 3 * 10 ** 7 * 220 * 45 ** 2 * 64 < 10 ** 15)
    check('N^(3/4) > 1e15', N ** 3 > D(10) ** 60)
    c = D('2.52') * (D(10) / 9) ** 4 / (8 * D('0.974') ** 16)
    check('2.52 (10/9)^4 / (8 * 0.974^16) < 0.74', c < D('0.74'), fmt(c))
    check('0.74 + 0.01 = 3/4 < 4/5', D('0.74') + D('0.01') == D('0.75') < D('0.8'))

    print('--- the proof of the main theorem, the remark on the threshold, Section 8')
    check('10^25 < 2^84', 10 ** 25 < 2 ** 84)
    m23 = dict((key, val) for key, val, thr in margins(23)[2])
    check('remark on the threshold: inequality (ii) fails for N = 10^23', m23['ii'] < 0, 'log-ratio ' + fmt(m23['ii'], 6))
    s23 = (D('1.1') * 23 * ln10 + 2).ln() / 3
    b23 = (-(6 * ln2 - D('1.1')) * s23).exp() / 2
    check('remark on the threshold: (1/2) exp(-(6 log 2 - 11/10) s_N) > 0.00741 for N = 10^23', b23 > D('0.00741'),
          's_N = %s, bound = %s' % (fmt(s23, 6), fmt(b23, 6)))
    p = 8 * 3 * D(10) ** 7 * 220 * (45 * L) ** 2 / N
    check('Section 8: 8 * 3e7 * 220 * (45 log N)^2 / N < 1e-7', p < D('1e-7'), fmt(p))

    print()
    if FAIL:
        print('FAILED: %d check(s)' % len(FAIL))
        return 1
    print('All checks passed.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
