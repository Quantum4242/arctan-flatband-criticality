#!/usr/bin/env python3
"""Reproduce finite-chain zero-mode and Airy-boundary checks for the
Mallick–Andreanov (1,1) arctan model.

Dependencies: numpy, scipy; numba is optional but recommended for huge L.
All asymptotic predictions are numerical/matched-asymptotic checks, not
interval-certified proofs.
"""
import argparse
import math
import numpy as np
from scipy.special import airy
from scipy.integrate import simpson

try:
    from numba import njit

    @njit
    def _ipr_numba(L, alpha, xi):
        M = (L - 1) // 2
        c0 = 4.0 * xi / math.pi
        eps = alpha * c0 / L
        g = (4.0 / math.pi) * (1.0 + eps)  # k=0, J=2
        p_next = 0.0       # psi[M+1]
        p_cur = 1.0        # psi[M]
        s2 = 1.0
        s4 = 1.0
        for n in range(M, 0, -1):
            p_prev = g * math.atan(n / xi) * p_cur - p_next
            p_next = p_cur
            p_cur = p_prev
            s2 += p_cur * p_cur
            s4 += p_cur ** 4
        S2 = 2.0 * s2 - p_cur * p_cur
        S4 = 2.0 * s4 - p_cur ** 4
        return L * S4 / (S2 * S2)

    HAS_NUMBA = True
except Exception:
    HAS_NUMBA = False

    def _ipr_numba(L, alpha, xi):
        M = (L - 1) // 2
        c0 = 4.0 * xi / math.pi
        eps = alpha * c0 / L
        g = (4.0 / math.pi) * (1.0 + eps)
        p_next, p_cur = 0.0, 1.0
        s2, s4 = 1.0, 1.0
        for n in range(M, 0, -1):
            p_prev = g * math.atan(n / xi) * p_cur - p_next
            p_next, p_cur = p_cur, p_prev
            s2 += p_cur * p_cur
            s4 += p_cur ** 4
        S2 = 2.0 * s2 - p_cur * p_cur
        S4 = 2.0 * s4 - p_cur ** 4
        return L * S4 / (S2 * S2)


def finite_chain_Lipr(L, alpha, xi=5.0):
    if L < 3 or L % 2 != 1:
        raise ValueError("L must be an odd integer >= 3")
    return float(_ipr_numba(int(L), float(alpha), float(xi)))


def airy_constants(tau, X=3000.0, dx=0.005):
    """Return exact D(tau) and numerical finite-part C(tau).

    D(tau) = -1/[pi^2(Ai(tau)^2+Bi(tau)^2)] follows from
    d/dx[x Phi^2 - Phi'^2] = Phi^2 and the Airy Wronskian.
    C(tau) is approximated by grid Simpson integration; check convergence
    under changes of X and dx.
    """
    ai_t, _, bi_t, _ = airy(tau)
    D = -1.0 / (math.pi ** 2 * (ai_t * ai_t + bi_t * bi_t))

    n = int(math.ceil((X + tau) / dx))
    xs = np.linspace(-X, tau, n + 1)
    ai_x, _, bi_x, _ = airy(xs)
    den = math.hypot(ai_t, bi_t)
    phi = (bi_t * ai_x - ai_t * bi_x) / den
    int4 = simpson(phi ** 4, x=xs)
    C = int4 - 3.0 / (8.0 * math.pi ** 2) * math.log(X)
    return float(D), float(C)


def airy_prediction(L, tau, xi=5.0, X=3000.0, dx=0.005):
    M = (L - 1) / 2.0
    c0 = 4.0 * xi / math.pi
    alpha = 1.0 + tau / (c0 ** (1.0 / 3.0) * M ** (1.0 / 3.0))
    D, C = airy_constants(tau, X=X, dx=dx)
    A = 2.0 / math.pi ** 2
    C0 = A * math.log(c0) - 6.0 / math.pi ** 2 + 16.0 * C
    deltaN = 4.0 * c0 ** (-1.0 / 6.0) * D * M ** (-1.0 / 6.0)
    pred = (A * math.log(M) + C0) / (1.0 + deltaN) ** 2
    return alpha, D, C, C0, deltaN, pred


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--large", action="store_true",
                    help="run L=2e8 and 4e8 for tau=-2,0,2 (Numba recommended)")
    ap.add_argument("--X", type=float, default=3000.0)
    ap.add_argument("--dx", type=float, default=0.005)
    args = ap.parse_args()

    print("Numba available:", HAS_NUMBA)
    print("Finite-chain zero mode by backward recurrence; k=0, xi=5.")
    Ls = [2_000_001, 20_000_001]
    if args.large:
        Ls += [200_000_001, 400_000_001]

    for tau in (-2.0, 0.0, 2.0):
        print(f"\nTAU={tau:g}")
        for L in Ls:
            alpha, D, C, C0, dN, pred = airy_prediction(
                L, tau, X=args.X, dx=args.dx
            )
            direct = finite_chain_Lipr(L, alpha)
            print(
                f"L={L:>12d} alpha={alpha:.12f} "
                f"direct={direct:.9f} pred={pred:.9f} "
                f"err={direct-pred:+.6e} D={D:.8f} C={C:.8f} "
                f"deltaN={dN:+.6e}"
            )


if __name__ == "__main__":
    main()
