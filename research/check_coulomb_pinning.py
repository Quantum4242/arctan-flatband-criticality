"""Holdout checks of the Coulomb Weyl line and the arctan gap coefficient."""
import math

import numpy as np
from numba import njit
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
from scipy.special import digamma


@njit
def wall_state(m, u, c, xi, coulomb):
    current, difference = 1., -1.
    for n in range(m,0,-1):
        tail = c/n if coulomb else (c/xi)*math.atan(xi/n)
        difference -= (u-tail)*current
        current -= difference
    previous = current+difference
    norm = math.hypot(current,previous)
    return current/norm,previous/norm


@njit
def sturm_count(m, j, lam, xi, energy):
    pivot = 1.
    count = 0
    for n in range(-m,m+1):
        diagonal = lam*math.atan(n/xi)-energy
        pivot = diagonal if n == -m else diagonal-j*j/pivot
        if pivot == 0.:
            pivot = -1e-300
        count += pivot < 0.
    return count


def coulomb_line(u, c):
    kappa = 2*math.asinh(math.sqrt(u)/2)
    nu = c/(2*math.sinh(kappa))
    t = 2*kappa
    def smooth_integrand(s):
        if s == 0:
            return nu-.5
        # Cancel the pole before integration.
        if s < 1e-4:
            return math.expm1(nu*s)/s+math.exp(nu*s)*(-.5+s/12-s**3/720)
        return math.exp(nu*s)/math.expm1(s)-1/s
    regular = -math.log(t)-digamma(nu)-np.euler_gamma
    regular -= quad(smooth_integrand,0,t,epsabs=1e-12)[0]
    angle = math.pi*(nu-round(nu))
    a = math.sin(angle)
    b = math.exp(-kappa)*a+c*math.exp(-nu*t)*(regular*a-math.pi*math.cos(angle))
    norm = math.hypot(a,b)
    return a/norm,b/norm


def compare_reference():
    for u,c in ((.019,3.1),(.0031,1.3),(.00032,2.5),(.0012,4.8)):
        turn = c/u
        m = math.ceil(turn+24*(turn*turn/c)**(1/3))
        a,b = wall_state(m,u,c,1.,True)
        x,y = coulomb_line(u,c)
        error = abs(a*y-b*x)
        assert error < 2e-10
        print(f'Coulomb u={u:g} c={c:g} projective error={error:.3g}')


def arctan_gap(xi, d):
    j = 2.
    lam = 4*(j+d)/math.pi
    c = lam*xi/j
    lead = (math.pi/xi)*d**1.5
    target = -.625-5*math.pi**2/(32*xi*xi)
    turn = xi/math.tan((2*d-1.5*lead)/lam)
    ell = ((turn*turn+xi*xi)/c)**(1/3)
    values = []
    for buffer in (18,24):
        m = math.ceil(turn+buffer*ell)
        def mismatch(z):
            energy = z*lead
            a,b = wall_state(m,(2*d-energy)/j,c,xi,False)
            x,y = wall_state(m,(2*d+energy)/j,c,xi,False)
            return a*y-b*x-(energy/j)*a*x
        ratio = brentq(mismatch,.75,1.25,xtol=5e-15)
        values.append(ratio)
    if d >= 1e-4:
        n = np.arange(-m,m+1,dtype=float)
        independent = eigh_tridiagonal(lam*np.arctan(n/xi),np.full(2*m,-j),
                                       select='i',select_range=(m+1,m+1),
                                       eigvals_only=True,tol=1e-15)[0]
        assert abs(independent-values[1]*lead)<5e-15
    coef = (values[1]-1)/d
    gap = values[1]*lead
    counts = (sturm_count(m,j,lam,xi,gap*(1-1e-4)),
              sturm_count(m,j,lam,xi,gap*(1+1e-4)))
    assert counts == (m+1,m+2)
    print(f'xi={xi:g} d={d:.1e} M={m} coefficient={coef:+.9f} '
          f'theory={target:+.9f} error={coef-target:+.4g} '
          f'wall_change={abs(values[0]-values[1])/d:.3g} sturm={counts}',flush=True)


if __name__ == '__main__':
    compare_reference()
    for width in (1.6,3.7,6.2):
        for distance in (4e-4,5e-5,6.25e-6,7.8125e-7):
            arctan_gap(width,distance)
