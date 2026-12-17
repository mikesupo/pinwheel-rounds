#!/usr/bin/env python3
"""S.A.I.L. Problem 02 v0.6, independent witness check by Claude.

Python 3 standard library only. Run with  python3 -I p02_witness.py [--grid]

Written from the manuscript text, not from Astra's verify.py. Each task's
visits are generated as (row, column) lists straight from the formulas of
Sections 3 and 4; only the F tasks are placed by filling unused columns.
The feasibility test is the literal one of Kanellopoulos, Definition 2
("every f consecutive entries contain at most one visit"), evaluated with
a sliding window, and separately as consecutive distances >= f.

Negative controls (each must FAIL, and the script checks that it does):
  C1  m = 3, b = 2 (k = 5, n = 11..14): outside the stated range.
  C2  original word with row 1 using N instead of n for the second A.
  C3  relaxed word with A kept at requirement d instead of d - 1.
  C4  b = 1 for k = 6..9 (all e): below the stated range n >= 3k - 4.
"""
import sys


def params(k, n):
    m = k - 2
    b, e = divmod(n - m, m + 1)
    return m, b, e, n - m * b + 1


def requirements(k, n, a_drop=0):
    m, b, e, d = params(k, n)
    f = {'T': 2, 'A': d - a_drop, 'B': d, 'C': d, 'Z': n + b}
    f.update({'E%d' % i: d for i in range(3, m)})
    f.update({'F%d' % i: n for i in range(1, n - 2 * m)})
    f.update({'X%d' % i: n + 1 for i in range(1, m)})
    return f


def visits(k, n, relaxed, variant=None):
    """label -> list of (row, col), rows 1..k, cols 1..n."""
    m, b, e, d = params(k, n)
    Hs = [m + i * b for i in range(m + 2)]          # H_0 .. H_{m+1}
    H, I, J, N = Hs[1], Hs[2], Hs[m], Hs[m + 1]
    v = {}
    for i in range(1, m):
        v['X%d' % i] = [(r, i + r - 1) for r in range(1, k + 1)]
    v['Z'] = [(r, Hs[r - 1]) for r in range(1, k + 1)]
    if relaxed:
        order = ['B', 'C'] + ['E%d' % i for i in range(3, m)] + ['A', 'T']
        for i, t in enumerate(order, 1):
            v[t] = [(r, Hs[i] if r <= i else i) for r in range(1, k + 1)]
    else:
        for i in range(3, m):
            v['E%d' % i] = [(r, Hs[i] if r <= i else i) for r in range(1, k + 1)]
        last = N if variant == 'C2' else n
        table = {1: ((H, I, J, last), 'ABCA'),
                 2: ((1, I, J, N), 'BCTA')}
        for r in range(3, m):
            table[r] = ((1, 2, J, N), 'BCTA')
        table[m] = ((1, 2, J, N), 'BCTB')
        table[m + 1] = ((1, 2, m, N), 'CATT')
        table[m + 2] = ((1, 2, m, m + 1), 'CBTA')
        for t in 'ABCT':
            v[t] = []
        for r in range(1, k + 1):
            cols, labels = table[r]
            for c, t in zip(cols, labels):
                v[t].append((r, c))
    # F tasks: rank-fill the unused columns of each row
    used = {r: set() for r in range(1, k + 1)}
    for t, lst in v.items():
        for r, c in lst:
            used[r].add(c)
    nF = n - 2 * m - 1
    for j in range(1, nF + 1):
        v['F%d' % j] = []
    for r in range(1, k + 1):
        free = [c for c in range(1, n + 1) if c not in used[r]]
        if len(free) != nF:
            raise ValueError(('free count', k, n, r, len(free), nF))
        for j, c in enumerate(free, 1):
            v['F%d' % j].append((r, c))
    return v


def word_of(k, n, v):
    w = [None] * (k * n)
    for t, lst in v.items():
        for r, c in lst:
            if not (1 <= r <= k and 1 <= c <= n):
                raise ValueError(('range', t, r, c))
            p = (r - 1) * n + (c - 1)
            if w[p] is not None:
                raise ValueError(('collision', t, w[p], r, c))
            w[p] = t
    if None in w:
        raise ValueError('hole')
    return w


def window_ok(w, f, k):
    """Literal Definition 2: every f_t consecutive entries hold <= 1 visit of t."""
    L = len(w)
    cnt = {t: 0 for t in f}
    for t in f:
        if sum(1 for x in w if x == t) != k:
            return False, (t, 'visits')
    for t, ft in f.items():
        if ft > L:
            return False, (t, 'f > kn')
        c = sum(1 for x in w[:ft] if x == t)
        if c > 1:
            return False, (t, 'window', 1)
        for s in range(1, L - ft + 1):
            c += (w[s + ft - 1] == t) - (w[s - 1] == t)
            if c > 1:
                return False, (t, 'window', s + 1)
    return True, None


def gaps(w):
    pos = {}
    for i, t in enumerate(w, 1):
        pos.setdefault(t, []).append(i)
    return {t: min(b - a for a, b in zip(p, p[1:])) for t, p in pos.items()}, pos


def gap_ok(w, f, k):
    g, pos = gaps(w)
    for t in f:
        if len(pos[t]) != k:
            return False, (t, 'visits')
        if g[t] < f[t]:
            return False, (t, 'gap', g[t], f[t])
    return True, None


def bad_rows(w, f, k, n):
    labels = set(f)
    return [r for r in range(1, k + 1) if set(w[(r - 1) * n:r * n]) != labels]


def check_pair(k, n, literal=False):
    m, b, e, d = params(k, n)
    out = {}
    f0 = requirements(k, n)
    f1 = requirements(k, n, a_drop=1)
    assert len(f0) == n and sum(1 for t in f0 if f0[t] < n) == k - 1
    assert sum(1 for t in f0 if f0[t] > n) == m
    w0 = word_of(k, n, visits(k, n, False))
    w1 = word_of(k, n, visits(k, n, True))
    wr = w0[::-1]
    for name, w, f in (('orig', w0, f0), ('rev', wr, f0), ('relax', w1, f1)):
        ok, why = gap_ok(w, f, k)
        if not ok:
            raise AssertionError((k, n, name, why))
        if literal:
            ok2, why2 = window_ok(w, f, k)
            if not ok2:
                raise AssertionError((k, n, name, 'window', why2))
    assert bad_rows(w0, f0, k, n) == [1, m, m + 1], (k, n, bad_rows(w0, f0, k, n))
    assert bad_rows(wr, f0, k, n) == sorted({2, 3, k}), (k, n)
    assert bad_rows(w1, f1, k, n) == [], (k, n)
    g0, pos0 = gaps(w0)
    g1, _ = gaps(w1)
    assert g1['A'] == d - 1, (k, n, g1['A'])
    # relaxed word fails if A keeps requirement d (control C3, per pair)
    assert not gap_ok(w1, f0, k)[0]
    # T's three exceptional gaps (d-1, N-m, m+e) as claimed in Section 3
    pT = pos0['T']
    dT = sorted(set(b2 - a2 for a2, b2 in zip(pT, pT[1:])) - {n})
    N = n - e
    assert dT == sorted({d - 1, N - m, m + e} - {n}), (k, n, dT)
    out['orig'] = g0
    out['relax'] = g1
    return out


def admissible_pairs(kmax, bmax):
    for k in range(5, kmax + 1):
        m = k - 2
        for b in range(3 if m == 3 else 2, bmax + 1):
            for e in range(m + 1):
                yield k, m + (m + 1) * b + e


def _attempt(k, n, variant=None):
    """None if the word is valid, otherwise the first reason it fails."""
    try:
        w = word_of(k, n, visits(k, n, False, variant))
    except ValueError as ex:
        return ex.args[0]
    ok, why = gap_ok(w, requirements(k, n), k)
    return None if ok else why


def controls():
    lines = []
    # C1: m = 3, b = 2  (k = 5, n = 11..14)
    res = [(n, _attempt(5, n)) for n in range(11, 15)]
    nfail = sum(1 for n, r in res if r is not None)
    lines.append('C1 k=5 n=11..14 (b=2): %d of 4 fail as they should; at n=11: %s'
                 % (nfail, res[0][1]))
    if nfail != 4:
        lines.append('UNEXPECTED C1')
    # C2: N instead of n in row 1 (fails exactly when e > (m-1)(b-1) - 2)
    tot = bad = 0
    for k, n in admissible_pairs(12, 6):
        m, b, e, d = params(k, n)
        r = _attempt(k, n, 'C2')
        pred_ok = e <= (m - 1) * (b - 1) - 2
        tot += 1
        bad += r is not None
        if (r is None) != pred_ok:
            lines.append('UNEXPECTED C2 %d %d' % (k, n))
    lines.append('C2 %d admissible pairs (k<=12, b<=6): %d fail, exactly those with e > (m-1)(b-1)-2'
                 % (tot, bad))
    # C3 is asserted inside check_pair for every pair
    lines.append('C3 relaxed word with A kept at d: fails at every checked pair (asserted per pair)')
    # C4: b = 1, m >= 4
    res = [(k, m + (m + 1) + e, _attempt(k, m + (m + 1) + e))
           for k in range(6, 10) for m in [k - 2] for e in range(m + 1)]
    nfail = sum(1 for k, n, r in res if r is not None)
    lines.append('C4 b=1, k=6..9, all e: %d of %d fail as they should; at k=6 n=9: %s'
                 % (nfail, len(res), res[0][2]))
    if nfail != len(res):
        lines.append('UNEXPECTED C4')
    return lines


def show(k, n):
    alias = {'A': 'A', 'B': 'B', 'C': 'C', 'E3': 'D', 'T': 'T', 'Z': 'Z',
             'X1': 'X', 'X2': 'Y', 'X3': 'W'}
    alias.update({'F%d' % i: str(i) for i in range(1, 6)})
    for relaxed in (False, True):
        w = word_of(k, n, visits(k, n, relaxed))
        print('relaxed' if relaxed else 'original')
        for r in range(k):
            print('  ' + ''.join(alias[t] for t in w[r * n:(r + 1) * n]))
        g, _ = gaps(w)
        print('  min gaps A B C D T:', tuple(g[t] for t in ('A', 'B', 'C', 'E3', 'T')))


if __name__ == '__main__':
    show(6, 14)
    for k, n in [(5, 15), (6, 14), (6, 18), (7, 17), (5, 18), (8, 20), (9, 31)]:
        check_pair(k, n, literal=True)
        print('PASS literal-window', k, n)
    for line in controls():
        print(line)
        if 'UNEXPECTED' in line:
            sys.exit('a control did not behave as predicted')
    if '--grid' in sys.argv:
        cnt = 0
        for k, n in admissible_pairs(50, 8):
            check_pair(k, n)
            cnt += 1
        print('PASS grid k=5..50, b<=8, all e:', cnt, 'pairs')
        cnt2 = 0
        for k, n in admissible_pairs(16, 20):
            if n >= 5 * (k - 1):  # b > 8 region not in the grid above
                m, b, e, d = params(k, n)
                if b > 8:
                    check_pair(k, n, literal=(k * n <= 400))
                    cnt2 += 1
        print('PASS extra k=5..16, 9<=b<=20, all e:', cnt2, 'pairs')
        for k, n in [(51, 200), (60, 300), (120, 500), (300, 1500)]:
            check_pair(k, n)
            print('PASS extra', k, n)
