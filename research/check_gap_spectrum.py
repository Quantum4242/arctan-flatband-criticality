"""Check gaps by direct tridiagonal eigenvalue selection in large open chains."""
import math

import numpy as np
from numba import njit
from scipy.linalg import eigh_tridiagonal


@njit
def sturm_count(diag, energy):
    pivot = diag[0] - energy
    count = int(pivot < 0)
    for value in diag[1:]:
        if abs(pivot) < 1e-280:
            pivot = -1e-280
        pivot = value - energy - 1/pivot
        count += int(pivot < 0)
    return count


def main():
    xi = 5.0
    c0 = 4.0*xi/math.pi
    for T in (500, 2000, 8000, 32000):
        g = 2/math.atan(T/xi)
        eps = math.pi*g/4-1
        # At s=1/2 the largest turning distance is about 2*T.
        M = 4*T
        z = np.arange(-M, M+1, dtype=float)
        v = g*np.arctan(z/xi)
        hop = -np.ones(2*M)
        # Reflection anticommutes with the finite Jacobi matrix. Simplicity
        # makes index M the only zero and M+1 the first positive eigenvalue.
        first = eigh_tridiagonal(v, hop, select="i", select_range=(M+1,M+1),
                                 eigvals_only=True)[0]
        below = sturm_count(v, first*(1-1e-4))
        above = sturm_count(v, first*(1+1e-4))
        assert (below,above) == (M+1,M+2)
        end = sturm_count(v, eps)-1
        spectrum = eigh_tridiagonal(v, hop, select="i", select_range=(M+1,end),
                                    eigvals_only=True)
        j = np.arange(1, spectrum.size+1)
        left = xi*np.tan((2-spectrum)/g)
        right = xi*np.tan((2+spectrum)/g)
        phase = 0.5*np.sqrt(c0)*(np.sqrt(right)-np.sqrt(left))
        err = np.max(np.abs(phase-j))
        scaled = spectrum[:3]*T**1.5/(2*math.sqrt(c0))
        print(f"T={T:>5} levels={spectrum.size:>2} first_three={scaled}"
              f" max_phase_error={err:.7g} sturm_bracket=({below},{above})")


if __name__ == "__main__":
    main()

