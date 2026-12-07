"""Numerical checks for the fixed-alpha turning-point asymptotics.
Needs the dependencies of arctan_airylayer_repro.py. No interval arithmetic.
"""
import math

from arctan_airylayer_repro import HAS_NUMBA, airy, np, simpson

if HAS_NUMBA:
    from numba import njit
else:
    def njit(function):
        return function


@njit
def lipr_scaled(L, alpha, xi):
    M = (L - 1) // 2
    c0 = 4.0 * xi / math.pi
    g = (4.0 / math.pi) * (1.0 + alpha * c0 / L)
    p_next, p_cur = 0.0, 1.0
    s2, s4 = 1.0, 1.0
    for n in range(M, 0, -1):
        p_prev = g * math.atan(n / xi) * p_cur - p_next
        p_next, p_cur = p_cur, p_prev
        if abs(p_cur) > 1e50:
            p_cur *= 1e-50
            p_next *= 1e-50
            s2 *= 1e-100
            s4 *= 1e-200
        p2 = p_cur * p_cur
        s2 += p2
        s4 += p2 * p2
    return (M + 0.5) * (s4 - 0.5*p_cur**4) / (s2 - 0.5*p_cur**2)**2


def main():
    xi = 5.0
    c0 = 4.0 * xi / math.pi
    grid = np.linspace(-3000, 12, 602401)
    ca = simpson(airy(grid)[0]**4, x=grid) - 3*math.log(3000)/(8*math.pi**2)
    print(f"C_Ai={ca:.9f}; Numba={HAS_NUMBA}")
    for alpha in (1.1, 1.5, 2.5):
        for L in (2_000_001, 20_000_001, 200_000_001):
            eps = alpha*c0/L
            T = xi/math.tan(math.pi*eps/(2*(1+eps)))
            prediction = alpha*(2/math.pi**2*math.log(T*c0) - 6/math.pi**2 + 16*ca)
            direct = lipr_scaled(L, alpha, xi)
            print(f"{alpha:g} {L:>10} {direct:.9f} {prediction:.9f} {direct-prediction:+.6g}")


if __name__ == "__main__":
    main()

