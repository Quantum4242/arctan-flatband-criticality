"""Compare the boundary-window participation moments to the Airy asymptotic."""
import math

from arctan_airylayer_repro import HAS_NUMBA, airy, np, simpson

if HAS_NUMBA:
    from numba import njit
else:
    def njit(function):
        return function


@njit
def moments(M, g, xi):
    y_next, y = 0., 1.
    s2, s6, s8, first, second = 1., 1., 1., float(M), float(M)*M
    for z in range(M, 0, -1):
        y_next, y = y, g*math.atan(z/xi)*y-y_next
        p2 = y*y
        s2 += p2
        s6 += p2**3
        s8 += p2**4
        first += (z-1)*p2
        second += float(z-1)*(z-1)*p2
    s2 -= 0.5*y*y
    s6 -= 0.5*y**6
    s8 -= 0.5*y**8
    return s6/(4*s2**3), s8/(8*s2**4), first/(M*s2), second/(M*M*s2)


def main():
    xi = 5.
    c0 = 4*xi/math.pi
    for tau in (-2., 0., 2.):
        ai, _, bi, _ = airy(tau)
        den = math.hypot(ai, bi)
        D = -1/(math.pi*den)**2
        xx = np.linspace(-5000., tau, 1_000_001)
        aa, _, bb, _ = airy(xx)
        phi = (bi*aa-ai*bb)/den
        constants = [2**(p+1)*c0**((p-2)/6)*simpson(phi**(2*p), x=xx)
                     for p in (3,4)]
        print(f"tau={tau:g} constants {constants[0]:.8g} {constants[1]:.8g}")
        for M in (1_000_000, 10_000_000, 100_000_000):
            alpha = 1+tau/(c0*M)**(1/3)
            g = (4/math.pi)*(1+alpha*c0/(2*M+1))
            p3, p4, mean, second = moments(M,g,xi)
            norm = 1+4*c0**(-1/6)*D*M**(-1/6)
            ratios = [z*M**(5*p/6-2/3)*norm**p/c
                      for z,p,c in zip((p3,p4),(3,4),constants)]
            print(f"M={M:>9} ratios={ratios[0]:.8f} {ratios[1]:.8f}"
                  f" mean={mean:.8f} second={second:.8f}")


if __name__ == "__main__":
    main()

