"""Numerical test of the fixed-site asymptotic and its absolute phase."""
import math
import cmath

from arctan_airylayer_repro import HAS_NUMBA

if HAS_NUMBA:
    from numba import njit
else:
    def njit(function):
        return function


@njit
def center(M, g, xi):
    nxt, cur, s2 = 0., 1., 1.
    for n in range(M,0,-1):
        nxt, cur = cur, g*math.atan(n/xi)*cur-nxt
        s2 += cur*cur
    return cur*cur/(2*s2-cur*cur)


@njit
def critical_center(N, xi):
    c = 4*xi/math.pi
    nxt = ((N+1)/c)**0.25*cmath.exp(2j*math.sqrt(c*(N+1)))
    cur = (N/c)**0.25*cmath.exp(2j*math.sqrt(c*N))
    for n in range(N,0,-1):
        nxt, cur = cur, (4/math.pi)*math.atan(n/xi)*cur-nxt
    return cur


def main():
    xi = 5.
    c = 4*xi/math.pi
    w0 = critical_center(4_000_000,xi)
    print(f"w0={w0.real:.9f}{w0.imag:+.9f}j")
    for turns in (100,400,1000):
        for phase in (0.15,0.45,0.75):
            theta = math.pi*(turns+phase)
            T = (2*(theta-math.pi/4)/math.pi)**2/c
            g = 2/math.atan(T/xi)
            ell = ((T*T+xi*xi)/(g*xi))**(1/3)
            M = math.ceil(T+18*ell)
            obtained = T**1.5*center(M,g,xi)
            predicted = 2*math.sqrt(c)/math.pi*(cmath.exp(1j*theta)*w0.conjugate()).imag**2
            print(f"T={T:>12.2f} phase={phase:.2f} local={obtained:.8f} predicted={predicted:.8f}"
                  f" error={obtained-predicted:+.6f}")


if __name__ == "__main__":
    main()

