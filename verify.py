#!/usr/bin/env python3
"""Exact rational verification for the three-term progression upper bound < 1/3.7338.

Uses Python standard-library fractions.Fraction and itertools only (zero external
dependencies, zero floating-point arithmetic, zero floating-point tolerances).

Certifies:
  1. Theorem 1 (Replica-Permutation Multi-Slot Shuffle Bound): exact algebraic
     coupling identities (B1) and (B2), lambda_2 < min(1, 2*(s - nu)/t) for
     1 < c <= 2 (strictly exceeding the single-row Gibbs-proxy ceiling
     2*(s - nu)/(t + (c - 1)*nu)), plus exact finite-state enumerations on
     concrete (n, l) arrays with exact Fraction interval bounds on ln.
  2. Theorem 2 (Unconditional physical list-price bound & contact assembly):
     - Main threshold A_0 = 1.7338 (every exponent strictly below 1/3.7338),
     - High-margin companion showcase A_0 = 1.7339 (every exponent strictly
       below 1/3.7339, using c_0 = 2.000001, c_1 = 10^7, t_bdd = 1.00001),
     - Full v = 1 + rho*nu, c = 3 - v payoff curve across rho in {3/4, 1/2, 1/4}
       (A_0 = 1.7268, 1.7202, 1.7145, all with theta = 0).
  3. Theorem 3 (Exact 12/7 physical list-price theorem up to u = 36/35, all
     rho in [0, 1/5]): single universal rational 2-cutoff tuple proving
     P(u) >= (3 - (36/(35*t))*u) log_L w(E_0) - o(k) for every A_0 in (12/7, 2],
     all A in [A_0, 2], all 0 <= nu <= 1/7, and all 0 <= u <= t (t > 36/35),
     plus explicit perturbed witness at A_0 = 1.7145, t = 36/35 + 1/20000.
  4. Adversarial negative controls confirming parameter perturbations are rejected.
"""
from fractions import Fraction
import itertools

F = Fraction


def floor_dec(x: Fraction, digits: int) -> str:
    """Exact decimal floor of a nonnegative Fraction (never rounds up)."""
    assert x >= 0
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    ip, fp = divmod(scaled, scale)
    return f"{ip}.{fp:0{digits}d}"


def signed_dec(x: Fraction, digits: int) -> str:
    """Exact signed decimal truncation toward zero of a Fraction."""
    if x >= 0:
        return "+" + floor_dec(x, digits)
    return "-" + floor_dec(-x, digits)


# ---------------------------------------------------------------------------
# Exact Fraction interval arithmetic for natural logarithms (zero float)
# ---------------------------------------------------------------------------

def _ln_atanh_bounds(m: Fraction, terms: int = 16):
    """Return exact (lo, hi) Fraction bounds for ln(m) with 1 <= m <= 2."""
    assert F(1) <= m <= F(2)
    if m == F(1):
        return F(0), F(0)
    u = (m - 1) / (m + 1)
    u2 = u * u
    lo = F(0)
    p = u
    for k in range(terms):
        lo += p / (2 * k + 1)
        p *= u2
    lo *= 2
    rem = 2 * p / ((2 * terms + 1) * (1 - u2))
    return lo, lo + rem


_LN2_LO, _LN2_HI = _ln_atanh_bounds(F(2), terms=18)


def ln_bounds(r: Fraction, terms: int = 16):
    """Return exact (lo, hi) Fraction bounds for ln(r) for any Fraction r > 0."""
    assert r > 0
    e = 0
    m = r
    while m >= F(2):
        m /= 2
        e += 1
    while m < F(1):
        m *= 2
        e -= 1
    mlo, mhi = _ln_atanh_bounds(m, terms=terms)
    if e >= 0:
        return e * _LN2_LO + mlo, e * _LN2_HI + mhi
    return e * _LN2_HI + mlo, e * _LN2_LO + mhi


def add_iv(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub_iv(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale_iv(c: Fraction, a):
    if c >= 0:
        return c * a[0], c * a[1]
    return c * a[1], c * a[0]


def entropy_iv(probs):
    """Exact Fraction interval for Shannon entropy H(p) = -sum_{p>0} p ln(p)."""
    total = (F(0), F(0))
    for p in probs:
        if p > 0:
            total = add_iv(total, scale_iv(-p, ln_bounds(p)))
    return total


# ---------------------------------------------------------------------------
# Core two-cutoff coupled skipping exact rational verifier
# ---------------------------------------------------------------------------

def verify_two_cutoff(
    label,
    A,
    nu,
    t,
    c,
    s,
    l2,
    l1s,
    Bmin,
    epsJ,
    slope_cap,
    nu_cap,
    p1,
    w2_1,
    th_1,
    lf1,
    D1,
    w2_2,
    th_2,
    lf2,
    D2,
    Btail=F(4),
    N_tiles=120,
    l2_cap_override=None,
    verbose=True,
):
    """Verify all shared, per-experiment, skipping, and tiled low-gain bounds."""
    p2 = 1 - p1
    w1_1 = 1 - w2_1 - th_1
    w1_2 = 1 - w2_2 - th_2
    assert 0 < p1 < 1 and p1 + p2 == 1
    assert w1_1 > 0 and w2_1 >= 0 and th_1 >= 0 and w1_1 + w2_1 + th_1 == 1
    assert w1_2 > 0 and w2_2 >= 0 and th_2 >= 0 and w1_2 + w2_2 + th_2 == 1

    mu = (2 - c) / (3 - c)
    a_par = t / (3 - c)
    B0 = (c * A - t) / (c - 1)
    xi = A + s
    hi = A + s / 2
    alpha_v = s / A
    cret = 3 - 2 * alpha_v
    a0 = 1 - 2 * alpha_v * (1 - mu)
    b0 = (2 * a_par - A) * alpha_v
    l2_cap = l2_cap_override if l2_cap_override is not None else min(F(1), 2 * (s - nu) / t)

    # 1. Core domain, sampling, and replica-permutation shuffle inequalities
    assert F(1) < A <= F(2), "A domain"
    assert F(1) < c <= F(2), "c domain"
    assert c >= 3 - t, "c >= 3 - t"
    assert F(1) <= a_par and F(0) <= mu < F(1), "a_par / mu domain"
    assert B0 > Bmin, "B0 > Bmin"
    assert Bmin > A > t >= F(1), "Bmin > A > t >= 1"
    assert (c - 1) / c < slope_cap, "slope_cap"
    assert nu < nu_cap, "nu < nu_cap"
    assert Bmin - t > 2 * nu_cap, "Bmin - t > 2*nu_cap"
    assert (Bmin - t) / c > nu_cap, "(Bmin - t)/c > nu_cap"
    assert s + nu < F(1), "s + nu < 1"
    assert (A + s) / 2 + nu < A, "(A + s)/2 + nu < A"
    assert 2 * s < A, "2*s < A"
    assert cret > F(2), "cret > 2"
    assert 2 * nu < epsJ < Bmin - t, "epsJ bounds"
    assert t + 2 * epsJ + nu < xi, "t + 2*epsJ + nu < xi"
    assert F(0) < l2 < F(1), "0 < l2 < 1"
    assert l2 < l2_cap, "l2 < l2_cap"
    assert l2 * c < F(2), "l2 * c < 2"
    assert 2 * s / Bmin < l1s < F(1), "2*s/Bmin < l1s < 1"

    # 2. Per-experiment blend constraints
    exps = []
    for pr, w1, w2, th, lf, Dr in [
        (p1, w1_1, w2_1, th_1, lf1, D1),
        (p2, w1_2, w2_2, th_2, lf2, D2),
    ]:
        assert F(0) < lf < 2 * s / Bmin < l1s < F(1), "lf ordering"
        assert Dr > F(0), "Dr > 0"
        d_r = w2 * l2 + th * (2 - a0) - 2 * mu
        assert w1 * lf > w2 * (c - 1) * l2 + th * (cret - 2), "info_coeff_balance"
        assert w1 * lf + d_r > F(0), "alpha_min > 0"
        c0_r = 1 - w1 * l1s - w2 * l2 - 2 * th
        assert c0_r > F(0), "c0_r > 0"
        ceff_r = w2 * c * l2 + th * cret
        H_r = 2 * a_par + th * b0
        exps.append((pr, w1, w2, th, lf, d_r, c0_r, ceff_r, Dr, H_r))

    Hbar = sum(e[0] * e[9] for e in exps)
    c0_bar = sum(e[0] * e[6] for e in exps)
    th_bar = sum(e[0] * e[3] for e in exps)
    assert c0_bar > F(0), "c0_bar > 0"

    # 3. Exact global infimum of Psi_bar(d) over all d >= 0
    def psi_r(e, u, closed_at_Dr):
        pr, w1, w2, th, lf, d_r, c0_r, ceff_r, Dr, H_r = e
        base = c0_r * (xi + u)
        if (u <= Dr) if closed_at_Dr else (u < Dr):
            return base + hi - (c0_r + ceff_r) * u
        return base

    psi_cands = [hi]
    for Dr_pt in (D1, D2):
        psi_cands.append(sum(e[0] * psi_r(e, Dr_pt, True) for e in exps))
        psi_cands.append(sum(e[0] * psi_r(e, Dr_pt, False) for e in exps))
    psi_min = min(psi_cands)
    assert hi > Hbar, "hi > Hbar"
    assert psi_min > Hbar, "psi_min > Hbar"

    # 4. Exact global infimum of G_bar(B, A + g) over B >= Bmin, 0 <= g <= Cgap(B)
    def Cgap(B):
        return nu_cap + slope_cap * (B - Bmin)

    def alp_bar(B):
        return sum(e[0] * (e[1] * max(e[4], 2 * s / B) + e[5]) for e in exps)

    extra_splits = [Bs for Bs in [Bmin + F("0.02"), F("2.55"), F("2.75")] if Bmin < Bs < Btail]
    turns = sorted(
        set([Bmin, Btail] + extra_splits + [2 * s / e[4] for e in exps if Bmin < 2 * s / e[4] < Btail])
    )
    G_compact_lb = F(1000)
    for k in range(len(turns) - 1):
        subL, subR = turns[k], turns[k + 1]
        for j in range(N_tiles):
            L = subL + (subR - subL) * F(j, N_tiles)
            R = subL + (subR - subL) * F(j + 1, N_tiles)
            a_lo = alp_bar(R)
            assert a_lo > F(0)
            pts = [(L, F(0)), (L, Cgap(L)), (R, F(0)), (R, Cgap(R))]
            for B_e in (L, R):
                g_r = (2 * B_e - 3 * A) / 3
                if F(0) <= g_r <= Cgap(B_e):
                    pts.append((B_e, g_r))
            B_r0 = F(3, 2) * A
            if L <= B_r0 <= R:
                pts.append((B_r0, F(0)))
            assert F(2) - 3 * slope_cap != F(0)
            B_rt = (3 * A + 3 * nu_cap - 3 * slope_cap * Bmin) / (2 - 3 * slope_cap)
            if L <= B_rt <= R:
                pts.append((B_rt, Cgap(B_rt)))
            tile_min = min(
                B_p
                - s
                - (1 - th_bar) * g_p
                - sum(e[0] * e[1] * max(F(0), e[4] * B_p - 2 * s) for e in exps)
                + a_lo * max(F(0), 3 * A + 3 * g_p - 2 * B_p)
                for B_p, g_p in pts
            )
            assert tile_min > Hbar, "low_tile > Hbar"
            if tile_min < G_compact_lb:
                G_compact_lb = tile_min

    # Tail B >= Btail: drop nonnegative coverage term alpha_bar(B)*(3C - 2B)_+ >= 0
    tail_slope = 1 - (1 - th_bar) * slope_cap - sum(e[0] * e[1] * e[4] for e in exps)
    tau_tail = sum(e[0] * e[1] * max(F(0), e[4] * Btail - 2 * s) for e in exps)
    G_tail = Btail - s - (1 - th_bar) * Cgap(Btail) - tau_tail
    assert tail_slope > F(0), "tail_slope > 0"
    assert G_tail > Hbar, "G_tail > Hbar"

    low_lb = min(G_compact_lb, G_tail)
    min_gap = min(hi - Hbar, psi_min - Hbar, low_lb - Hbar)
    assert min_gap > F(0), "min_gap > 0"

    if verbose:
        print(
            f"[PASS] {label}\n"
            f"       A_0={floor_dec(A, 4)} (1/(2+A_0)={floor_dec(1/(2+A), 7)}), "
            f"t={floor_dec(t, 6)}, c={floor_dec(c, 6)}, nu<={floor_dec(nu, 6)}, "
            f"l2={floor_dec(l2, 5)} < {floor_dec(l2_cap, 6)}\n"
            f"       H_bar={floor_dec(Hbar, 7)}... | hi={floor_dec(hi, 7)} ({signed_dec(hi - Hbar, 7)}) | "
            f"inf Psi_bar={floor_dec(psi_min, 7)} ({signed_dec(psi_min - Hbar, 7)}) | "
            f"inf G_bar>={floor_dec(low_lb, 7)} ({signed_dec(low_lb - Hbar, 7)})\n"
            f"       c0_bar={floor_dec(c0_bar, 5)} | tail(4)>={floor_dec(G_tail, 5)} "
            f"(slope>={floor_dec(tail_slope, 5)})"
        )
    return {
        "Hbar": Hbar,
        "hi": hi,
        "psi_min": psi_min,
        "low_lb": low_lb,
        "min_gap": min_gap,
        "c0_bar": c0_bar,
        "tail_slope": tail_slope,
        "G_tail": G_tail,
    }


def verify_contact_contradiction(label, A0, nu0, t, c, R, delta, d0, tc, c0, c1, tbdd, verbose=True):
    """Verify both bounded- and growing-multiplicity contact contradictions."""
    assert nu0 > 1 - A0 / 2, "nu0 > 1 - A0/2"
    assert R < A0 and R + nu0 < F(2), "R bounds"
    assert F(1) + nu0 < t and nu0 < delta, "t / delta bounds"
    assert t + delta < tc - 2 * nu0, "t + delta < tc - 2*nu0"
    assert t + delta < d0 < tc - nu0, "d0 bounds"
    assert t + 4 * delta < R, "t + 4*delta < R"
    assert F(1) + 2 * nu0 < tc < F("1.55") < R, "tc bounds"
    assert F(1) < tbdd < t, "tbdd bounds"

    z = 1 - c0 / c1
    bdd_lhs = (3 - (3 - c) * tbdd / t) * z
    grow_lhs = (3 - (3 - c) / t) * z
    assert bdd_lhs > c0, "bdd_lhs > c0"
    assert grow_lhs > c0, "grow_lhs > c0"
    if verbose:
        print(
            f"[PASS] {label}\n"
            f"       t+4*delta={floor_dec(t + 4 * delta, 6)} < R={floor_dec(R, 4)} < A_0={floor_dec(A0, 4)}\n"
            f"       bounded LHS>={floor_dec(bdd_lhs, 7)} > c_0={floor_dec(c0, 7)} | "
            f"growing LHS>={floor_dec(grow_lhs, 7)} > c_0={floor_dec(c0, 7)}"
        )
    return bdd_lhs, grow_lhs


# ---------------------------------------------------------------------------
# Part 1: Theorem 1 (Replica-Permutation Coupling & Exact Finite-State Checks)
# ---------------------------------------------------------------------------

def part1_theorem1_replica_coupling():
    print("=" * 78)
    print("PART 1: REPLICA-PERMUTATION COUPLING IDENTITIES & FINITE-STATE CHECKS")
    print("=" * 78)

    # 1A. Exact algebraic coupling check: lambda_2 < min(1, 2*(s - nu)/t)
    # strictly beats the single-row Gibbs-proxy ceiling 2*(s - nu)/(t + (c - 1)*nu)
    # and forces lambda_2 * c < 2 whenever 1 < c <= 2.
    s1, nu1, t1, c1 = F("0.5371"), F("0.133101"), F("1.133103"), F("1.866899")
    l2_old = 2 * (s1 - nu1) / (t1 + (c1 - 1) * nu1)
    l2_new = 2 * (s1 - nu1) / t1
    l2_val = F("0.71308")
    assert F(1) < c1 <= F(2)
    assert l2_old < l2_val < l2_new < F(1)
    assert l2_val * c1 < F(2)
    # Also verify exact redundancy of 2*s/(t + c*nu) whenever 1 < c <= 2 and l2 < 1:
    # 2*(s - nu)/t < 2*s/(t + c*nu)  <=>  (s - nu)*(t + c*nu) < s*t  <=>  c*s - t - c*nu < 0?
    # More directly: for 0 < lam2 < 1 and 1 < c <= 2, max(2, lam2*c) = 2, so the
    # partition-entropy coefficient in (2 - lam2)*H(Pi|V') + lam2*H(Pi) + lam2*(c-1)*I(V';Pi)
    # = 2*H(Pi|V') + lam2*c*I(V';Pi) <= 2*H(Pi) holds unconditionally.
    assert l2_new * c1 < F(2)
    print(
        f"[PASS] Replica-permutation lambda_2 upgrade at rho=1:\n"
        f"       Gibbs-proxy ceiling = {floor_dec(l2_old, 6)}, "
        f"replica-permutation bound = {floor_dec(l2_new, 6)} "
        f"(gain {signed_dec(l2_new - l2_old, 6)})\n"
        f"       chosen lambda_2 = {floor_dec(l2_val, 5)}, "
        f"lambda_2 * c = {floor_dec(l2_val * c1, 6)} < 2"
    )

    # 1B. Exact finite-state enumeration of (B1), (B2), and pointwise coupling identities
    # using 100% exact Fraction probabilities and exact Fraction ln intervals (zero float).
    def fact(m: int) -> int:
        res = 1
        for k in range(2, m + 1):
            res *= k
        return res

    def check_finite_exact(q_dict, n: int, l: int, name: str):
        assert sum(q_dict.values()) == F(1)
        words = list(q_dict.keys())
        Z_to_Ws = {}
        Z_probs = {}
        W_probs = []
        row0_marg = {w: F(0) for w in words}
        for idxs in itertools.product(range(len(words)), repeat=n):
            W = tuple(words[i] for i in idxs)
            p = F(1)
            for i in idxs:
                p *= q_dict[words[i]]
            if p == 0:
                continue
            W_probs.append(p)
            row0_marg[W[0]] += p
            Z = tuple(tuple(sorted(W[a][col] for a in range(n))) for col in range(l))
            Z_probs[Z] = Z_probs.get(Z, F(0)) + p
            Z_to_Ws.setdefault(Z, []).append((W, p))
        assert sum(W_probs) == F(1)
        assert row0_marg == q_dict

        # Exact entropy H(W) = n * H(q)
        H_q = entropy_iv(q_dict.values())
        H_W = scale_iv(F(n), H_q)

        # Exact entropy H(W_tilde) = H(Z) + E_Z[sum_i ln(n! / prod_x c_{i,x}!)]
        H_Wtilde = entropy_iv(Z_probs.values())
        n_fact = fact(n)
        for Z, pz in Z_probs.items():
            for col_ms in Z:
                cnt = {}
                for x in col_ms:
                    cnt[x] = cnt.get(x, 0) + 1
                den = 1
                for cx in cnt.values():
                    den *= fact(cx)
                H_Wtilde = add_iv(H_Wtilde, scale_iv(pz, ln_bounds(F(n_fact, den))))
        G_shuf = scale_iv(F(1, n), sub_iv(H_Wtilde, H_W))

        # Exact E_Z[D(q_Z || R_Z)], exact conditional partition law (7), and
        # exact Q_pi marginal identity sum_w Q_pi(w, v') == R_pi(v')
        def canon_pi(J):
            seen = {}
            blocks = []
            for i in range(l):
                key = J[i]
                if key not in seen:
                    seen[key] = len(blocks)
                    blocks.append([i])
                else:
                    blocks[seen[key]].append(i)
            return tuple(tuple(bl) for bl in blocks)

        EZ_D = (F(0), F(0))
        v_pi = {}
        pi_probs = {}
        Q_pi_marg = {}  # (pi, v) -> sum_w P(W=w) * R_pi(v; w)
        for Z, Wl in Z_to_Ws.items():
            pz = Z_probs[Z]
            qZ = {}
            for W, pW in Wl:
                qZ[W[0]] = qZ.get(W[0], F(0)) + pW / pz
            for v, qzv in qZ.items():
                rzv = F(1)
                for col in range(l):
                    rzv *= F(Z[col].count(v[col]), n)
                assert rzv > 0
                EZ_D = add_iv(EZ_D, scale_iv(pz * qzv, ln_bounds(qzv / rzv)))

            # Check exact conditional law P(Pi = pi | W=w, V'=v) == w_pi * R_pi(v; w) / R_Z(v)
            for W, pW in Wl:
                for v, qzv in qZ.items():
                    rzv = F(1)
                    for col in range(l):
                        rzv *= F(Z[col].count(v[col]), n)
                    lists = [[b for b in range(n) if W[b][col] == v[col]] for col in range(l)]
                    tot_j = 1
                    for lst in lists:
                        tot_j *= len(lst)
                    pi_counts = {}
                    for J in itertools.product(*lists):
                        pi = canon_pi(J)
                        pi_counts[pi] = pi_counts.get(pi, 0) + 1
                    # Verify formula (7): pi_counts[pi] / tot_j == w_pi * R_pi(v; W) / R_Z(v)
                    for pi, cnt_pi in pi_counts.items():
                        m = len(pi)
                        ff = 1
                        for k_i in range(m):
                            ff *= (n - k_i)
                        w_pi = F(ff, n ** l)
                        # Each J inducing pi corresponds to a unique distinct tuple (b_D)_{D in pi}
                        R_pi_vW = F(cnt_pi, ff)
                        lhs_cond = F(cnt_pi, tot_j)
                        rhs_cond = w_pi * R_pi_vW / rzv
                        assert lhs_cond == rhs_cond
                        # Accumulate joint (v, pi) probability P(W=w, V'=v, Pi=pi) = pW * qzv * lhs_cond
                        prob_wvpi = pW * qzv * lhs_cond
                        v_pi[(v, pi)] = v_pi.get((v, pi), F(0)) + prob_wvpi
                        pi_probs[pi] = pi_probs.get(pi, F(0)) + prob_wvpi

                # Accumulate exact marginal sum_w P(W=w) * R_pi(v; w) over all v and all pi
                # Check for every partition with |pi| <= n
                all_pis = set(canon_pi(J) for J in itertools.product(range(n), repeat=l))
                for pi in all_pis:
                    m = len(pi)
                    ff = 1
                    for k_i in range(m):
                        ff *= (n - k_i)
                    # Enumerate all distinct (b_D) tuples and map to the induced word v
                    for b_tuple in itertools.permutations(range(n), m):
                        v_list = [None] * l
                        for idx_b, D in enumerate(pi):
                            row_b = b_tuple[idx_b]
                            for col in D:
                                v_list[col] = W[row_b][col]
                        v_out = tuple(v_list)
                        key = (pi, v_out)
                        Q_pi_marg[key] = Q_pi_marg.get(key, F(0)) + pW * F(1, ff)

        assert sum(v_pi.values()) == F(1)
        assert sum(pi_probs.values()) == F(1)

        # Verify exact block-product marginal identity: sum_w Q_pi(w, v') == R_pi(v') for EVERY (pi, v')!
        q_block = {}

        def get_q_block(D, vals):
            key = (D, vals)
            if key not in q_block:
                q_block[key] = sum(
                    pq for w2, pq in q_dict.items() if tuple(w2[i] for i in D) == vals
                )
            return q_block[key]

        all_pis = set(canon_pi(J) for J in itertools.product(range(n), repeat=l))
        for pi in all_pis:
            # Check normalization sum_{v'} Q_pi_marg(pi, v') == 1 and pointwise match to R_pi(v')
            tot_pi = F(0)
            for (pi_k, v_k), mass in Q_pi_marg.items():
                if pi_k != pi:
                    continue
                tot_pi += mass
                r_pi_v = F(1)
                for D in pi:
                    r_pi_v *= get_q_block(D, tuple(v_k[i] for i in D))
                assert mass == r_pi_v
            assert tot_pi == F(1)

        # Exact Fraction interval checks for (B1) and (B2):
        H_VPi = entropy_iv(v_pi.values())
        H_Pi_V = sub_iv(H_VPi, H_q)
        Ed = sum(p * (l - len(pi)) for pi, p in pi_probs.items())
        ln_nfact_over_n = scale_iv(F(1, n), ln_bounds(F(n_fact)))
        B1_rhs = sub_iv(scale_iv(Ed, ln_nfact_over_n), H_Pi_V)
        assert G_shuf[0] > B1_rhs[1]  # Strict certified (B1) with zero floating-point drift!

        H_Pi = entropy_iv(pi_probs.values())
        E_log_inv_w = (F(0), F(0))
        CN = (F(0), F(0))
        for pi, ppi in pi_probs.items():
            m = len(pi)
            ff = 1
            for k_i in range(m):
                ff *= (n - k_i)
            inv_w_pi = F(n ** l, ff)
            E_log_inv_w = add_iv(E_log_inv_w, scale_iv(ppi, ln_bounds(inv_w_pi)))
            for v in words:
                pv = v_pi.get((v, pi), F(0)) / ppi
                if pv == 0:
                    continue
                r_pi_v = F(1)
                for D in pi:
                    r_pi_v *= get_q_block(D, tuple(v[i] for i in D))
                CN = add_iv(CN, scale_iv(ppi * pv, ln_bounds(pv / r_pi_v)))
        B2_rhs = add_iv(sub_iv(E_log_inv_w, H_Pi), CN)
        assert EZ_D[0] > B2_rhs[1]         # Strict certified (B2) with zero floating-point drift
        assert G_shuf[0] > EZ_D[1] - F(l)  # Strict certified first inequality of (B2)

        print(
            f"[PASS] Exact finite-state {name} (n={n}, l={l}): "
            f"identities exact (==), "
            f"G_shuf>={floor_dec(G_shuf[0], 5)} > B1<={signed_dec(B1_rhs[1], 5)}, "
            f"E_Z[D]>={floor_dec(EZ_D[0], 5)} > B2<={signed_dec(B2_rhs[1], 5)}"
        )

    check_finite_exact(
        {(0, 0): F(1, 5), (1, 1): F(1, 5), (2, 2): F(1, 5), (3, 3): F(1, 5), (4, 4): F(1, 5)},
        4, 2, "diag5_posB1",
    )
    check_finite_exact(
        {(0, 0, 0): F(1, 4), (1, 1, 1): F(1, 4), (2, 2, 2): F(1, 4), (3, 3, 3): F(1, 4)},
        3, 3, "diag4",
    )
    check_finite_exact(
        {(0, 0, 0): F(4, 10), (0, 1, 1): F(3, 10), (1, 0, 1): F(2, 10), (1, 1, 0): F(1, 10)},
        3, 3, "parity_asym",
    )
    check_finite_exact(
        {(0, 0, 0): F(7, 20), (1, 1, 1): F(7, 20), (0, 1, 2): F(3, 20), (2, 0, 1): F(3, 20)},
        3, 3, "poisoned_mix",
    )


# ---------------------------------------------------------------------------
# Part 2: Theorem 2 (Unconditional < 1/3.7338, Showcase < 1/3.7339, Payoff Curve)
# ---------------------------------------------------------------------------

def part2_theorem2_and_payoff_curve():
    print("\n" + "=" * 78)
    print("PART 2: UNCONDITIONAL < 1/3.7338, SHOWCASE < 1/3.7339, AND PAYOFF CURVE")
    print("=" * 78)

    # 2A. Main Unconditional Theorem: A_0 = 1.7338 (< 1/3.7338)
    A1 = F("1.7338")
    nu1 = F("0.133101")
    t1 = F("1.133103")
    c1 = F("1.866899")
    assert nu1 > 1 - A1 / 2 and t1 > 1 + nu1 and c1 > 3 - t1

    verify_two_cutoff(
        label="Main physical theorem (rho=1, A_0 = 1.7338, exponent < 1/3.7338)",
        A=A1,
        nu=nu1,
        t=t1,
        c=c1,
        s=F("0.5371"),
        l2=F("0.71308"),
        l1s=F("0.44266"),
        Bmin=F("2.42670"),
        epsJ=F("0.30"),
        slope_cap=F("0.4644"),
        nu_cap=F("0.13311"),
        p1=F("0.5458"),
        w2_1=F("0.37688"),
        th_1=F("0.0520"),
        lf1=F("0.44260"),
        D1=F("2.00246"),
        w2_2=F("0.2385"),
        th_2=F(0),
        lf2=F("0.194"),
        D2=F("2.471"),
        N_tiles=120,
    )
    verify_contact_contradiction(
        label="Main contact assembly (A_0 = 1.7338)",
        A0=A1,
        nu0=nu1,
        t=t1,
        c=c1,
        R=F("1.73"),
        delta=F("0.1332"),
        d0=F("1.32"),
        tc=F("1.54"),
        c0=F("2.0000005"),
        c1=F(10 ** 8),
        tbdd=F("1.000001"),
    )

    # 2B. High-Margin Literal-Contact Showcase: A_0 = 1.7339 (< 1/3.7339)
    A2 = F("1.7339")
    nu2 = F("0.13306")
    t2 = F("1.13308")
    c2 = F("1.86695")
    assert nu2 > 1 - A2 / 2 and t2 > 1 + nu2 and c2 > 3 - t2

    verify_two_cutoff(
        label="Companion showcase (rho=1, A_0 = 1.7339, exponent < 1/3.7339)",
        A=A2,
        nu=nu2,
        t=t2,
        c=c2,
        s=F("0.5371"),
        l2=F("0.7131"),
        l1s=F("0.4427"),
        Bmin=F("2.4268"),
        epsJ=F("0.30"),
        slope_cap=F("0.465"),
        nu_cap=F("0.1331"),
        p1=F("0.546"),
        w2_1=F("0.3768"),
        th_1=F("0.0520"),
        lf1=F("0.4425"),
        D1=F("2.0028"),
        w2_2=F("0.238"),
        th_2=F(0),
        lf2=F("0.194"),
        D2=F("2.473"),
        N_tiles=120,
    )
    verify_contact_contradiction(
        label="Companion contact assembly (A_0 = 1.7339, c_0=2.000001, c_1=10^7, t_bdd=1.00001)",
        A0=A2,
        nu0=nu2,
        t=t2,
        c=c2,
        R=F("1.73"),
        delta=F("0.1332"),
        d0=F("1.32"),
        tc=F("1.54"),
        c0=F("2.000001"),
        c1=F(10 ** 7),
        tbdd=F("1.00001"),
    )

    # 2C. Full v = 1 + rho*nu, c = 3 - v payoff curve for rho in {3/4, 1/2, 1/4} (theta = 0)
    # rho = 3/4: A_0 = 1.7268
    A_34, nu_34, t_34, c_34 = F("1.7268"), F("0.136601"), F("1.102453"), F("1.897549")
    assert nu_34 > 1 - A_34 / 2 and t_34 > 1 + F(3, 4) * nu_34 and c_34 > 3 - t_34
    verify_two_cutoff(
        label="Payoff curve rho = 3/4 (A_0 = 1.7268, theta = 0)",
        A=A_34,
        nu=nu_34,
        t=t_34,
        c=c_34,
        s=F("0.5465"),
        l2=F("0.74361"),
        l1s=F("0.45122"),
        Bmin=F("2.42238"),
        epsJ=F("0.30"),
        slope_cap=F("0.4731"),
        nu_cap=F("0.13661"),
        p1=F("0.662"),
        w2_1=F("0.4033"),
        th_1=F(0),
        lf1=F("0.45115"),
        D1=F("2.0002"),
        w2_2=F("0.268"),
        th_2=F(0),
        lf2=F("0.245"),
        D2=F("2.357"),
        N_tiles=120,
    )

    # rho = 1/2: A_0 = 1.7202
    A_12, nu_12, t_12, c_12 = F("1.7202"), F("0.139901"), F("1.069953"), F("1.930049")
    assert nu_12 > 1 - A_12 / 2 and t_12 > 1 + F(1, 2) * nu_12 and c_12 > 3 - t_12
    verify_two_cutoff(
        label="Payoff curve rho = 1/2 (A_0 = 1.7202, theta = 0)",
        A=A_12,
        nu=nu_12,
        t=t_12,
        c=c_12,
        s=F("0.55977"),
        l2=F("0.78483"),
        l1s=F("0.46280"),
        Bmin=F("2.41915"),
        epsJ=F("0.30"),
        slope_cap=F("0.482"),
        nu_cap=F("0.13991"),
        p1=F("0.560"),
        w2_1=F("0.3849"),
        th_1=F(0),
        lf1=F("0.4568"),
        D1=F("2.0075"),
        w2_2=F("0.247"),
        th_2=F(0),
        lf2=F("0.240"),
        D2=F("2.404"),
        N_tiles=120,
    )

    # rho = 1/4: A_0 = 1.7145
    A_14, nu_14, t_14, c_14 = F("1.7145"), F("0.142751"), F("1.035690"), F("1.964312")
    assert nu_14 > 1 - A_14 / 2 and t_14 > 1 + F(1, 4) * nu_14 and c_14 > 3 - t_14
    verify_two_cutoff(
        label="Payoff curve rho = 1/4 (A_0 = 1.7145, theta = 0)",
        A=A_14,
        nu=nu_14,
        t=t_14,
        c=c_14,
        s=F("0.57106"),
        l2=F("0.82709"),
        l1s=F("0.47230"),
        Bmin=F("2.41840"),
        epsJ=F("0.30"),
        slope_cap=F("0.4910"),
        nu_cap=F("0.14276"),
        p1=F("0.634"),
        w2_1=F("0.3561"),
        th_1=F(0),
        lf1=F("0.4411"),
        D1=F("2.0406"),
        w2_2=F("0.1815"),
        th_2=F(0),
        lf2=F("0.177"),
        D2=F("2.637"),
        N_tiles=120,
    )


# ---------------------------------------------------------------------------
# Part 3: Theorem 3 (Exact 12/7 Physical List-Price Theorem up to u = 36/35)
# ---------------------------------------------------------------------------

def part3_theorem3_exact_12_7():
    print("\n" + "=" * 78)
    print("PART 3: EXACT 12/7 PHYSICAL LIST-PRICE THEOREM (u <= 36/35, rho in [0, 1/5])")
    print("=" * 78)

    # 3A. Universal boundary certificate at (A, nu, t0, c, s, theta) = (12/7, 1/7, 36/35, 69/35, 4/7, 0)
    A = F(12, 7)
    nu = F(1, 7)
    s = F(4, 7)
    t0 = F(36, 35)
    c = F(69, 35)
    assert t0 == F(1) + F(1, 5) * nu
    assert c == F(3) - t0
    mu = (2 - c) / (3 - c)
    assert mu == F(1, 36)
    a_par = t0 / (3 - c)
    assert a_par == F(1)
    B0 = (c * A - t0) / (c - 1)
    assert B0 == F(288, 119)
    l2_max = 2 * (s - nu) / t0
    assert l2_max == F(5, 6)
    l1_at_B0 = 2 * s / B0
    assert l1_at_B0 == F(17, 36)
    xi = A + s
    hi = A + s / 2
    assert xi == F(16, 7) and hi == F(2)

    # Single universal rational 2-cutoff tuple (independent of A_0 in (12/7, 2])
    l2 = F(833, 1000)
    l1s = F(473, 1000)
    epsJ = F(2, 5)
    p1 = F(7, 10)
    p2 = F(3, 10)
    w2_1 = F(351, 1000)
    w1_1 = 1 - w2_1
    lf1 = F(439, 1000)
    D1 = F(2047, 1000)
    w2_2 = F(14, 100)
    w1_2 = 1 - w2_2
    lf2 = F(133, 1000)
    D2 = F(2831, 1000)

    # Verify all open parameter and sampling inequalities strictly at t_pert_cap = 36/35 + 1/10000
    t_pert_cap = t0 + F(1, 10000)
    B0_pert = (c * A - t_pert_cap) / (c - 1)
    assert B0_pert > F(2)  # so B_min = B0_pert > A_0 for EVERY A_0 in (12/7, 2]
    assert F(0) < l2 < 2 * (s - nu) / t_pert_cap < l2_max < F(1)
    assert 2 * s / B0 < 2 * s / B0_pert < l1s < F(1)
    assert F(0) < lf1 < F(4, 9) and F(0) < lf2 < F(4, 9)
    assert lf1 * F(18, 7) < 2 * s and lf2 * F(18, 7) < 2 * s
    assert w1_1 * lf1 > w2_1 * (c - 1) * l2
    assert w1_2 * lf2 > w2_2 * (c - 1) * l2
    assert w1_1 * lf1 + w2_1 * l2 - 2 * mu > F(0)
    assert w1_2 * lf2 + w2_2 * l2 - 2 * mu > F(0)
    c0_1 = 1 - w1_1 * l1s - w2_1 * l2
    c0_2 = 1 - w1_2 * l1s - w2_2 * l2
    ceff_1 = w2_1 * c * l2
    ceff_2 = w2_2 * c * l2
    assert c0_1 > F(0) and c0_2 > F(0)
    assert (c - 1) / c < F("0.493")
    assert nu < F("0.1430") < (B0_pert - t_pert_cap) / c
    assert B0_pert - t_pert_cap > 2 * F("0.1430")
    assert s + nu < F(1) and (A + s) / 2 + nu < A and 2 * s < A
    assert 2 * nu < epsJ < B0_pert - t_pert_cap and t_pert_cap + 2 * epsJ + nu < xi

    # Exact Psi_bar(xi + u) infimum at A = 12/7 (all breakpoints strictly > 2 + 7/10000)
    def psi_boundary(u, closed):
        tot = F(0)
        for pr, c0r, ceffr, Dr in [(p1, c0_1, ceff_1, D1), (p2, c0_2, ceff_2, D2)]:
            val = c0r * (xi + u)
            if (u <= Dr) if closed else (u < Dr):
                val += hi - (c0r + ceffr) * u
            tot += pr * val
        return tot

    psi_pts = [psi_boundary(D, cl) for D in (D1, D2) for cl in (True, False)]
    psi_min_bd = min(psi_pts)
    assert psi_min_bd > F(2) + F(7, 10000)

    # Exact three-region low-gain constants covering ALL B > 0, ALL C >= A_0, ALL A_0 in (12/7, 2]
    def alp_bar(B):
        return (
            p1 * (w1_1 * max(lf1, 2 * s / B) + w2_1 * l2 - 2 * mu)
            + p2 * (w1_2 * max(lf2, 2 * s / B) + w2_2 * l2 - 2 * mu)
        )

    a_18_7 = alp_bar(F(18, 7))
    a_min = p1 * (w1_1 * lf1 + w2_1 * l2 - 2 * mu) + p2 * (w1_2 * lf2 + w2_2 * l2 - 2 * mu)
    L_bar = p1 * w1_1 * lf1 + p2 * w1_2 * lf2
    assert a_18_7 > F(1, 2)
    assert 3 * a_min > F(1)
    assert F(1, 3) - L_bar > F(0)
    assert F(3, 2) * (1 - L_bar) > F("1.149")
    assert 3 * a_min > F("1.253")

    print(
        f"[PASS] Universal 12/7 boundary (A=12/7, nu=1/7, t_0=36/35, c=69/35, theta=0):\n"
        f"       B_0={B0} ({floor_dec(B0, 6)}), l2={floor_dec(l2, 3)} < {l2_max}, "
        f"2s/B_0={l1_at_B0} < l1s={floor_dec(l1s, 3)}\n"
        f"       inf_{{u>=0}} Psi_bar(xi+u) = {floor_dec(psi_min_bd, 7)} > 2.0007\n"
        f"       alp_bar(18/7) = {floor_dec(a_18_7, 6)} > 1/2, "
        f"3*alp_min = {floor_dec(3 * a_min, 6)} > 1,\n"
        f"       ridge slope 1/3 - L_bar = {floor_dec(F(1, 3) - L_bar, 6)} > 0, "
        f"(3/2)*(1 - L_bar) = {floor_dec(F(3, 2) * (1 - L_bar), 6)} > 1.149"
    )

    # 3B. Explicit perturbed witness at A_0 = 1.7145, t = 36/35 + 1/20000, c = 69/35, nu <= 1/7
    A_sh = F("1.7145")
    t_sh = F(36, 35) + F(1, 20000)
    assert nu > 1 - A_sh / 2 and t_sh > 1 + F(1, 5) * nu and c > 3 - t_sh
    verify_two_cutoff(
        label="Theorem 3 witness (all rho in [0, 1/5], A_0 = 1.7145, t = 36/35 + 1/20000, c = 69/35)",
        A=A_sh,
        nu=nu,
        t=t_sh,
        c=c,
        s=s,
        l2=l2,
        l1s=l1s,
        Bmin=F("2.4205"),
        epsJ=epsJ,
        slope_cap=F("0.493"),
        nu_cap=F("0.1430"),
        p1=p1,
        w2_1=w2_1,
        th_1=F(0),
        lf1=lf1,
        D1=D1,
        w2_2=w2_2,
        th_2=F(0),
        lf2=lf2,
        D2=D2,
        N_tiles=120,
    )
    for rho_test in [F(0), F(1, 20), F(1, 10), F(3, 20), F(1, 5)]:
        v_test = F(1) + rho_test * nu
        assert v_test < t_sh
        c_interp = F(3) - F(36, 35) * v_test / t_sh
        assert c_interp > F(3) - v_test
    print(
        f"[PASS] Short-slot interpolation verified across all rho in [0, 1/5]: "
        f"36/(35*t_sh) = {floor_dec(F(36, 35) / t_sh, 7)} < 1"
    )


# ---------------------------------------------------------------------------
# Part 4: Adversarial Negative Controls (Confirm Perturbations Fail Cleanly)
# ---------------------------------------------------------------------------

def part4_negative_controls():
    print("\n" + "=" * 78)
    print("PART 4: ADVERSARIAL NEGATIVE CONTROLS")
    print("=" * 78)

    base_17338 = dict(
        label="neg-control",
        A=F("1.7338"),
        nu=F("0.133101"),
        t=F("1.133103"),
        c=F("1.866899"),
        s=F("0.5371"),
        l2=F("0.71308"),
        l1s=F("0.44266"),
        Bmin=F("2.42670"),
        epsJ=F("0.30"),
        slope_cap=F("0.4644"),
        nu_cap=F("0.13311"),
        p1=F("0.5458"),
        w2_1=F("0.37688"),
        th_1=F("0.0520"),
        lf1=F("0.44260"),
        D1=F("2.00246"),
        w2_2=F("0.2385"),
        th_2=F(0),
        lf2=F("0.194"),
        D2=F("2.471"),
        N_tiles=120,
        verbose=False,
    )

    def expect_fail(desc, expected_tag, fn):
        try:
            fn()
        except AssertionError as exc:
            if expected_tag not in str(exc):
                raise RuntimeError(
                    f"Negative control {desc!r} failed with unexpected tag {str(exc)!r} "
                    f"(expected {expected_tag!r})"
                )
            print(f"[PASS] Negative control rejected at [{expected_tag}]: {desc}")
            return
        raise RuntimeError(f"Negative control unexpectedly PASSED: {desc}")

    # 1. Exceed replica-permutation lambda_2 ceiling 2*(s - nu)/t
    bad1 = dict(base_17338, l2=F("0.71309"))
    expect_fail("lambda_2 = 0.71309 > 2*(s - nu)/t", "l2 < l2_cap", lambda: verify_two_cutoff(**bad1))

    # 2. Enforce old Gibbs-proxy ceiling 2*(s - nu)/(t + (c - 1)*nu)
    old_cap = 2 * (base_17338["s"] - base_17338["nu"]) / (
        base_17338["t"] + (base_17338["c"] - 1) * base_17338["nu"]
    )
    bad2 = dict(base_17338, l2_cap_override=old_cap)
    expect_fail(
        "old Gibbs-proxy cap rejects lambda_2 = 0.71308",
        "l2 < l2_cap",
        lambda: verify_two_cutoff(**bad2),
    )

    # 3. Push A_0 down by 0.0001 (A_0 = 1.7337) at fixed tuple -> breaks B0 > Bmin
    bad3 = dict(base_17338, A=F("1.7337"))
    expect_fail(
        "A_0 = 1.7337 violates B0 > Bmin at fixed tuple",
        "B0 > Bmin",
        lambda: verify_two_cutoff(**bad3),
    )

    # 4. Break Psi_bar skipping margin by widening Delta_1
    bad4 = dict(base_17338, D1=F("2.00300"))
    expect_fail(
        "Delta_1 = 2.00300 violates Psi_bar > H_bar",
        "psi_min > Hbar",
        lambda: verify_two_cutoff(**bad4),
    )

    # 5. Break G_bar low tiling margin while Psi_bar still passes (lower w2_2 slightly)
    bad5 = dict(base_17338, w2_2=F("0.2380"))
    expect_fail(
        "w2_2 = 0.2380 violates G_bar > H_bar low tiling margin",
        "low_tile > Hbar",
        lambda: verify_two_cutoff(**bad5),
    )

    # 6. Break contact contradiction by raising c_0 above bounded-kappa LHS
    expect_fail(
        "c_0 = 2.0000010 exceeds bounded-kappa LHS at A_0 = 1.7338",
        "bdd_lhs > c0",
        lambda: verify_contact_contradiction(
            label="neg-contact",
            A0=F("1.7338"),
            nu0=F("0.133101"),
            t=F("1.133103"),
            c=F("1.866899"),
            R=F("1.73"),
            delta=F("0.1332"),
            d0=F("1.32"),
            tc=F("1.54"),
            c0=F("2.0000010"),
            c1=F(10 ** 8),
            tbdd=F("1.000001"),
            verbose=False,
        ),
    )

    # 7. Break Theorem 3 witness specifically at hi > Hbar (all open checks pass at t = 36/35 + 1/5000, Bmin = 2.4203)
    expect_fail(
        "Theorem 3 witness with t = 36/35 + 1/5000, Bmin = 2.4203 fails hi > Hbar",
        "hi > Hbar",
        lambda: verify_two_cutoff(
            label="neg-thm3",
            A=F("1.7145"),
            nu=F(1, 7),
            t=F(36, 35) + F(1, 5000),
            c=F(69, 35),
            s=F(4, 7),
            l2=F(833, 1000),
            l1s=F(473, 1000),
            Bmin=F("2.4203"),
            epsJ=F(2, 5),
            slope_cap=F("0.493"),
            nu_cap=F("0.1430"),
            p1=F(7, 10),
            w2_1=F(351, 1000),
            th_1=F(0),
            lf1=F(439, 1000),
            D1=F(2047, 1000),
            w2_2=F(14, 100),
            th_2=F(0),
            lf2=F(133, 1000),
            D2=F(2831, 1000),
            N_tiles=120,
            verbose=False,
        ),
    )


def main():
    print("=" * 78)
    print("EXACT RATIONAL VERIFICATION FOR r_3(N) <= N exp(-c (log N)^{1/3.7338 - eps})")
    print("=" * 78)
    part1_theorem1_replica_coupling()
    part2_theorem2_and_payoff_curve()
    part3_theorem3_exact_12_7()
    part4_negative_controls()
    print("\nPASS")


if __name__ == "__main__":
    main()
