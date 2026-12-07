"""Holdout check of the finite-wall second-order expansion."""
import math

import numpy as np
from scipy.linalg import eigh_tridiagonal

from arctan_airylayer_repro import airy_constants, finite_chain_Lipr

# Fixed before running. These values do not occur in the earlier wall checks.
TAUS = (-3.25, 0.85, 3.5)
SIZES = (147_457, 524_287, 1_835_009)
LEVELS = (1, 2, 3)


def main():
    xi = 5.0
    c0 = 4*xi/math.pi
    for tau in TAUS:
        D, C = airy_constants(tau, X=4096, dx=1/256)
        a = 4*c0**(-1/6)*D
        b = tau*c0**(-1/3)
        print(f"tau={tau:+g} D={D:+.9f} C={C:+.9f}", flush=True)
        for M in SIZES:
            L = 2*M+1
            t = M**(-1/6)
            alpha = 1+b*t*t
            g = (4/math.pi)*(1+alpha*c0/L)
            z = np.arange(-M,M+1,dtype=float)
            eigenvalues = eigh_tridiagonal(g*np.arctan(z/xi), -np.ones(2*M),
                                             select="i", select_range=(M+1,M+max(LEVELS)),
                                             eigvals_only=True, check_finite=False,
                                             tol=1e-15)
            for j in LEVELS:
                actual = eigenvalues[j-1]*M**1.5/(2*math.sqrt(c0))
                first = j/(1+a*t)
                second = j/(1+a*t-1.5*b*t*t)
                polynomial = j*(1-a*t+(a*a+1.5*b)*t*t)
                print(f"M={M:>7} j={j} actual={actual:.9f}"
                      f" first_err={actual-first:+.6g} second_err={actual-second:+.6g}"
                      f" polynomial_err={actual-polynomial:+.6g}", flush=True)

            measured_ipr = finite_chain_Lipr(L,alpha,xi)
            base = 2/math.pi**2*math.log(M*c0)-6/math.pi**2+16*C
            first_ipr = base/(1+a*t)**2
            second_ipr = (1+b*t*t)*first_ipr
            print(f"M={M:>7} LIPR={measured_ipr:.9f}"
                  f" first_err={measured_ipr-first_ipr:+.6g}"
                  f" second_err={measured_ipr-second_ipr:+.6g}", flush=True)


if __name__ == "__main__":
    main()

