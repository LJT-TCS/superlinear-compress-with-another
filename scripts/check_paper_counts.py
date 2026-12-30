"""Reproduce all exact integer and finite-automaton BFS calculations in the manuscript."""
from collections import deque


def bfs_cwa_threshold(step_a, step_b, p_idx):
    n = len(step_a)
    q = deque()
    dist = {}
    for other in range(n):
        if other != p_idx:
            pair = (p_idx, other) if p_idx < other else (other, p_idx)
            dist[pair] = 0
            q.append(pair)
    while q:
        u, v = q.popleft()
        d_uv = dist[(u, v)]
        for step in (step_a, step_b):
            nu, nv = step[u], step[v]
            if nu == nv:
                return d_uv + 1
            np = (nu, nv) if nu < nv else (nv, nu)
            if np not in dist:
                dist[np] = d_uv + 1
                q.append(np)
    raise RuntimeError("No merging word found")


def build_clock_family(d, trimmed=False):
    R = (2 * d + 1) if trimmed else (3 * d)
    L = d + 1
    m = R * L
    ell = (m - d) if trimmed else m
    x_ent = 0 if trimmed else d

    states = [("P", 0)]
    states += [("A", x) for x in range(m)]
    states += [("S", y) for y in range(R, m)]
    states += [("E", i) for i in range(ell)]
    states += [("I", i) for i in range(ell)]
    idx = {s: k for k, s in enumerate(states)}
    n = len(states)

    def f_jump(x):
        return x + (m - x) // L

    step_a = [0] * n
    step_b = [0] * n
    for s, k in idx.items():
        kind, v = s
        if kind == "P":
            sa, sb = ("P", 0), ("I", 0)
        elif kind == "A":
            sa = ("A", v + 1 if v + 1 < m else 0)
            sb = ("S", f_jump(v))
        elif kind == "S":
            sa = ("S", v + 1) if v + 1 < m else ("A", 0)
            sb = ("S", v) if v + 1 < m else ("E", 0)
        elif kind == "E":
            sa = ("E", v + 1) if v + 1 < ell else ("I", x_ent)
            sb = ("E", 0) if v == 0 else ("S", f_jump(v - 1))
        elif kind == "I":
            sa = ("I", v + 1) if v + 1 < ell else ("A", x_ent)
            sb = ("P", 0)
        step_a[k] = idx[sa]
        step_b[k] = idx[sb]
    return n, step_a, step_b, idx[("P", 0)]


def main():
    # 1. M_d^* exact BFS checks (sharpness of d >= 3: d=1 -> 12 < 13, d=2 -> 45 < 47, d=3..5 -> exact mu_P(d))
    expected_star = {1: 12, 2: 45, 3: 123, 4: 259, 5: 473}
    for d, exp_mu in expected_star.items():
        n, sa, sb, p = build_clock_family(d, trimmed=False)
        assert n == 12 * d * d + 9 * d + 1
        mu_poly = 3 * d**3 + 3 * d**2 + 4 * d + 3
        bfs_mu = bfs_cwa_threshold(sa, sb, p)
        assert bfs_mu == exp_mu, (d, bfs_mu, exp_mu)
        if d >= 3:
            assert bfs_mu == mu_poly

    # 2. M_d^{**} trimmed-funnel exact BFS checks & polynomial domination identity (eq. 4)
    for d in range(20):
        n_tr = 8 * d * d + 8 * d + 4
        mu_tr = 2 * d**3 + 3 * d**2 + 3 * d + 3
        R, L = 2 * d + 1, d + 1
        m = R * L
        W = m - R + 1
        assert mu_tr == (m - d + 1) + (d * W + 1)
        assert 128 * mu_tr * mu_tr == n_tr**3 + (384 * d**4 + 1792 * d**3 + 2304 * d**2 + 1920 * d + 1088)
        assert 128 * mu_tr * mu_tr > n_tr**3

    for d in (3, 4, 5):
        n, sa, sb, p = build_clock_family(d, trimmed=True)
        assert n == 8 * d * d + 8 * d + 4
        bfs_mu = bfs_cwa_threshold(sa, sb, p)
        assert bfs_mu == 2 * d**3 + 3 * d**2 + 3 * d + 3

    # 3. Linear-conjecture refutation gap at d = 4C + 3 (eq. 3) and quarter-square identity
    for C in range(1, 25):
        d = 4 * C + 3
        n_s = 12 * d * d + 9 * d + 1
        mu_p = 3 * d**3 + 3 * d**2 + 4 * d + 3
        assert mu_p - C * n_s == 156 * C * C + 276 * C + 123 > 0

    for n in range(2, 50):
        T = n // 2 - 1
        assert 2 * ((T + 1) * (n - 1 - T) + (n * n) // 4 - T) == n * n - n + 2 > n * (n - 1)

    print("All exact integer and BFS manuscript checks passed (M_d^* d=1..5, M_d^{**} d=3..5, eqs. 3-4, quarter-square).")


if __name__ == "__main__":
    main()
