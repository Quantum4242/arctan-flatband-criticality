"""Holdout check of the constant M**(-1/3) term of wall-window L*IPR."""
import math

import numpy as np
from scipy.integrate import simpson
from scipy.special import airy

from numba import njit


@njit
def moments(M, g, eps, xi):
    cur, difference = 1.0, -1.0
    second, fourth = 1.0, 1.0
    for n in range(M, 0, -1):
        detuning = 2*eps-g*math.atan(xi/n)
        difference -= detuning*cur
        cur -= difference
        square = cur*cur
        second += square
        fourth += square*square
    return second-0.5*cur**2, fourth-0.5*cur**4


def wall_amplitude(M, xi, T, ell):
    nodes, weights = np.polynomial.legendre.leggauss(32)
    nodes, weights = (nodes+1)/2, weights/2
    wall = (M+1-T)/ell
    u = ell/T*wall
    beta = T*T/(T*T+xi*xi)
    sampled = u*nodes[:,None]**2*nodes
    profiles = (1/(1+beta*(2*sampled+sampled**2)))@weights
    H = (3*((nodes**2*np.sqrt(profiles))@weights))**(2/3)
    F = (1/(1+beta*(2*u*nodes+(u*nodes)**2)))@weights
    zeta_prime = math.sqrt(F/H)
    ai, _, bi, _ = airy(wall*H)
    # Phi vanishes at the wall, so replacing the adjacent value by its
    # first derivative times one lattice step has relative error O(ell^-2).
    return math.sqrt(zeta_prime/(math.pi*ell*(ai*ai+bi*bi)))


def finite_parts(tau, X):
    ai, _, bi, _ = airy(tau)
    delta = math.atan2(ai, bi)
    D = -1/(math.pi**2*(ai*ai+bi*bi))
    x = np.linspace(-X,tau,math.ceil((X+tau)*256)+1)
    ax, _, bx, _ = airy(x)
    phi = math.cos(delta)*ax-math.sin(delta)*bx
    dphi = -math.pi*D*(math.sin(delta)*ax+math.cos(delta)*bx)
    phi4 = phi**4
    a0 = 3/(8*math.pi**2)
    C = simpson(phi4,x=x)-a0*math.log(X)
    Cprime = simpson(4*phi**3*dphi,x=x)
    K = simpson(x*phi4,x=x)+a0*(X-1)
    phase = 2/3*X**1.5+math.pi/4-delta
    # Leading oscillatory tail of x*Phi^4 minus its mean.
    K += (-math.sin(2*phase)/4+math.sin(4*phase)/32)/(math.pi**2*math.sqrt(X))
    return D,C,Cprime,K


def main():
    xi = 5.
    c0 = 4*xi/math.pi
    for tau in (-2.4,0.6,2.8):
        coarse = finite_parts(tau,1024.)
        D,C,Cprime,K = finite_parts(tau,4096.)
        coeff = 16/math.pi**2*(-tau/8+6/5*(3/8+math.pi**2*K)
                                -8/15*math.pi**2*tau*tau*Cprime)
        print(f"tau={tau:+g} D={D:+.9f} C={C:+.9f} Cprime={Cprime:+.9f}"
              f" K={K:+.9f} deltaK={K-coarse[3]:+.3g} coeff_mu={coeff:+.8f}",flush=True)
        for M in (311_993,2_495_939,19_967_503,159_740_027):
            L = 2*M+1
            t = M**(-1/6)
            mu = c0**(-1/3)*t*t
            alpha = 1+tau*mu
            eps = alpha*c0/L
            g = (4/math.pi)*(1+eps)
            c = g*xi
            T = xi/math.tan(math.pi*eps/(2*(1+eps)))
            ell = ((T*T+xi*xi)/c)**(1/3)
            s2,s4 = moments(M,g,eps,xi)
            observed = (M+0.5)*s4/s2**2
            prior = (1+tau*mu)*(2/math.pi**2*math.log(M*c0)-6/math.pi**2+16*C)
            prior /= (1+4*c0**(-1/6)*D*t)**2
            G = (c*s4*wall_amplitude(M,xi,T,ell)**4/T**2
                 - 3/8*(math.log(T/ell)-1)-math.pi**2*C)/mu
            G_target = coeff*math.pi**2/16+tau/8
            print(f"M={M:>8} observed={observed:.9f} prior_residual={observed-prior:+.6g}"
                  f" residual_over_mu={(observed-prior)/mu:+.7f}"
                  f" corrected_residual={observed-prior-mu*coeff:+.6g}"
                  f" G={G:+.6f}/{G_target:+.6f}",flush=True)


if __name__ == "__main__":
    main()

