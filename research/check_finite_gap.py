"""Check the Airy wall correction to the nearest finite-chain eigenvalue."""
import math

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
from scipy.special import airy


def matched_eigenvalue(M, g, xi, guess):
    c = g*xi
    nodes, weights = np.polynomial.legendre.leggauss(32)
    nodes, weights = (nodes+1)/2, weights/2

    def phase(e):
        turn = xi*math.tan((2+e)/g)
        ell = ((turn*turn+xi*xi)/c)**(1/3)
        x = (M+1-turn)/ell
        u = (ell/turn)*x*nodes**2
        beta = turn*turn/(turn*turn+xi*xi)
        F = (1/(1+beta*(2*u[:,None]*nodes+(u[:,None]*nodes)**2)))@weights
        zeta = x*(3*((nodes**2*np.sqrt(F))@weights))**(2/3)
        ai, _, bi, _ = airy(zeta)
        return (math.sqrt(turn), math.atan2(ai, bi))

    _, anchor = phase(0)

    def mismatch(e):
        tr, d1 = phase(e)
        tl, d2 = phase(-e)
        d1 = math.remainder(d1-anchor, 2*math.pi)
        d2 = math.remainder(d2-anchor, 2*math.pi)
        return math.pi/2*math.sqrt(c)*(tr-tl)-d1+d2-math.pi

    return brentq(mismatch, 0, 2*guess, xtol=5e-16)


def main():
    xi = 5.
    c0 = 4*xi/math.pi
    for tau in (-2.,0.,2.):
        a, _, b, _ = airy(tau)
        D = -1/(math.pi**2*(a*a+b*b))
        for M in (25_000, 100_000, 400_000, 1_600_000):
            alpha = 1+tau/(c0*M)**(1/3)
            g = (4/math.pi)*(1+alpha*c0/(2*M+1))
            z = np.arange(-M,M+1,dtype=float)
            diag = g*np.arctan(z/xi)
            off = -np.ones(2*M)
            positive = eigh_tridiagonal(diag, off, select="i",
                                        select_range=(M+1,M+1),
                                        eigvals_only=True, check_finite=False)[0]
            scaled = positive*M**1.5/(2*math.sqrt(c0))
            corrected = 1/(1+4*c0**(-1/6)*D*M**(-1/6))
            matched = matched_eigenvalue(M,g,xi,positive)*M**1.5/(2*math.sqrt(c0))
            inferred_D = (1/scaled-1)/(4*c0**(-1/6)*M**(-1/6))
            T = xi/math.tan(math.pi*(alpha*c0/(2*M+1))/(2*(1+alpha*c0/(2*M+1))))
            c = g*xi
            bulk = (T/M)**1.5*math.sqrt(c0/c)*(1+(xi/T)**2)
            inferred_centered = (1/scaled-bulk)/(4*c0**(-1/6)*M**(-1/6))
            drift = -1.5*tau*c0**(-1/3)
            measured_drift = M**(1/3)*(1/scaled-1-4*c0**(-1/6)*D*M**(-1/6))
            print(f"tau={tau:+g} M={M:>7} scaled={scaled:.8f} corrected={corrected:.8f}"
                  f" matched_error={scaled-matched:+.3g}"
                  f" D={D:+.6f} inferred_D={inferred_D:+.6f}"
                  f" centered_D={inferred_centered:+.6f}"
                  f" drift={measured_drift:+.6f}/{drift:+.6f}")


if __name__ == "__main__":
    main()

