"""Check the alternating low-energy local spectral weights numerically."""
import cmath
import math

import numpy as np
from scipy.linalg import eigh_tridiagonal

from check_local_amplitude import critical_center


def main():
    xi = 5.
    c0 = 4*xi/math.pi
    w = critical_center(4_000_000,xi)
    pair_limit = 2*math.sqrt(c0)/math.pi*abs(w)**2
    for turns in (25,100,200):
        phase = math.pi*(turns+0.15)
        T = (2*(phase-math.pi/4)/math.pi)**2/c0
        g = 2/math.atan(T/xi)
        ell = ((T*T+xi*xi)/(g*xi))**(1/3)
        M = math.ceil(T+20*ell)
        z = np.arange(-M,M+1,dtype=float)
        e, vec = eigh_tridiagonal(g*np.arctan(z/xi),
                                   -np.ones(2*M), select="i",
                                   select_range=(M,M+3), check_finite=False)
        values = T**1.5*vec[M,:]**2
        prediction = np.array([2*math.sqrt(c0)/math.pi*
                               (cmath.exp(1j*(phase+j*math.pi/2))*w.conjugate()).imag**2
                               for j in range(4)])
        print(f"T={T:>9.2f} weight={values} predicted={prediction}")
        print(f"  pair01={values[:2].sum():.8f} pair_limit={pair_limit:.8f}"
              f" max_error={np.max(np.abs(values-prediction)):.5g}")

    sites = np.array([-8,-3,-1,0,1,3,8])
    # Recover w(1) independently from the same distant critical initial data.
    from numba import njit

    @njit
    def critical_pair(N):
        a = ((N+1)/c0)**0.25*cmath.exp(2j*math.sqrt(c0*(N+1)))
        b = (N/c0)**0.25*cmath.exp(2j*math.sqrt(c0*N))
        for n in range(N,0,-1):
            a,b = b,(4/math.pi)*math.atan(n/xi)*b-a
        return b,a

    w, w_next = critical_pair(4_000_000)
    local = [w,w_next]
    for n in range(1,8):
        local.append((4/math.pi)*math.atan(n/xi)*local[-1]-local[-2])
    expected = np.abs(np.array(local)[np.abs(sites)])**2/(2*math.pi)
    for T in (500,2000,8000,32000):
        g = 2/math.atan(T/xi)
        epsilon = math.pi*g/4-1
        M = 4*T
        z = np.arange(-M,M+1,dtype=float)
        diag, off = g*np.arctan(z/xi), -np.ones(2*M)
        # Use an asymmetric window to check both signs of z separately.
        energies, vec = eigh_tridiagonal(diag,off,select="v",
                                          select_range=(epsilon/5,epsilon),
                                          check_finite=False)
        densities = np.sum(vec[M+sites,:]**2,axis=1)/(0.8*epsilon)
        print(f"T={T:>5} positive_lines={energies.size:>3}"
              f" max_abs_error={np.max(np.abs(densities-expected)):.6g}")
        for site,density,target in zip(sites,densities,expected):
            print(f" z={site:+3} density={density:.8f} limit={target:.8f}")


if __name__ == "__main__":
    main()

