"""Check the near-edge 1/j^2 law of the same arctan Jacobi chain."""
import cmath
import math

import numpy as np
from numba import njit
from scipy.linalg import eigh_tridiagonal


@njit
def center_pair(N, g, xi, energy, nxt, cur):
    for n in range(N, 0, -1):
        nxt, cur = cur, (g*math.atan(n/xi)-energy)*cur-nxt
        if abs(cur) > 1e50:
            nxt, cur = nxt*1e-50, cur*1e-50
    return cur, nxt


def reference_phase(g, xi, edge, N):
    c = g*xi
    initial = [(j/c)**0.25*cmath.exp(2j*math.sqrt(c*j)) for j in (N+1,N)]
    w0, w1 = center_pair(N, g, xi, edge, *initial)
    l0, l1 = center_pair(1000, g, xi, -edge, 0.0, 1.0)
    left1 = l1-0.5*edge*l0
    determinant = w0*left1 - (w1+0.5*edge*w0)*l0
    return (cmath.phase(determinant)/math.pi-0.25) % 1


def main():
    xi = 5.0
    for g in (1.4, 1.8):
        edge = g*math.pi/2-2
        c = g*xi
        coarse = reference_phase(g, xi, edge, 4_000_000)
        reference = reference_phase(g, xi, edge, 16_000_000)
        print(f"g={g:g} edge={edge:.9f} reference_mod1={reference:.8f}"
              f" reference_delta={reference-coarse:+.3g}")
        for j in (60,160,400,800,1600):
            M = math.ceil(1.5*4*(j+20)**2/c)
            def solve(half_width):
                z = np.arange(-half_width, half_width+1, dtype=float)
                hop = -np.ones(2*half_width)
                index = half_width+j
                return eigh_tridiagonal(g*np.arctan(z/xi), hop, select="i",
                                        select_range=(index,index), tol=2e-15,
                                        eigvals_only=True,check_finite=False)[0]
            value = solve(M)
            shifted = c/(2*math.sqrt(edge-value))-j
            wrapped_error = (shifted-reference+0.5) % 1 - 0.5
            cutoff_delta = abs(solve(math.ceil(1.3*M))-value) if j in (400,1600) else math.nan
            print(f"j={j:4} M={M:8} level={value:.12f} phase_offset={shifted:+.7f}"
                  f" wrapped_error={wrapped_error:+.7f} cutoff_delta={cutoff_delta:.3g}")


if __name__ == "__main__":
    main()

