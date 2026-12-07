"""Certify exact k=0 pinning for one infinite arctan chain."""
import math

import numpy as np
from mpmath import iv
from numba import njit
from scipy.linalg import eigh_tridiagonal


@njit
def inertia(lower, upper, j, energy, shift_left, shift_right):
    lo, hi = 1.0, 1.0
    count = 0
    j2lo = np.nextafter(j*j, -np.inf)
    j2hi = np.nextafter(j*j, np.inf)
    for n in range(len(lower)):
        shift = shift_left if n == 0 else shift_right if n == len(lower)-1 else 0.0
        dl = np.nextafter(np.nextafter(lower[n]+shift, -np.inf)-energy, -np.inf)
        du = np.nextafter(np.nextafter(upper[n]+shift, np.inf)-energy, np.inf)
        if n:
            if lo > 0:
                qlo = np.nextafter(j2lo/hi, -np.inf)
                qhi = np.nextafter(j2hi/lo, np.inf)
            else:
                qlo = np.nextafter(j2hi/hi, -np.inf)
                qhi = np.nextafter(j2lo/lo, np.inf)
            dl = np.nextafter(dl-qhi, -np.inf)
            du = np.nextafter(du-qlo, np.inf)
        lo, hi = dl, du
        if hi < 0:
            count += 1
        elif lo <= 0:
            return -1
    return count


def certify(numerator, denominator, m, step_power, lambda_radius):
    lam, xi = iv.mpf(numerator)/denominator, 5
    radius = iv.mpf(lambda_radius)
    gap_shift = iv.pi/2*radius
    diag = [lam*iv.atan2(iv.mpf(n),iv.mpf(xi)) for n in range(-m,m+1)]
    lower = np.array([math.nextafter(float(v.a),-math.inf) for v in diag])
    upper = np.array([math.nextafter(float(v.b),math.inf) for v in diag])
    tail_lower = float((lam*iv.atan2(iv.mpf(m+1),iv.mpf(xi))).a)
    tail_lower = math.nextafter(tail_lower,-math.inf)

    def lower_bound(j, energy):
        assert energy > 0 and iv.mpf(tail_lower) > 2*iv.mpf(j)+energy
        count = inertia(lower,upper,j,energy,0.,-j)
        return 0 <= count <= m+1

    def bracket(j):
        center = eigh_tridiagonal((lower+upper)/2,np.full(2*m,-j),select='i',
                                  select_range=(m+1,m+1),eigvals_only=True)[0]
        for radius in (2e-12,2e-11,2e-10):
            left, right = center-radius, center+radius
            if lower_bound(j,left) and inertia(lower,upper,j,right,j,0.) >= m+2:
                assert iv.mpf(tail_lower) > 2*iv.mpf(j)+right
                return left,right
        raise RuntimeError('Gap bracket failed')

    # Dyadic nodes keep every J and step exactly representable.
    h = 2.0**-step_power
    j0, j1 = 2-2*h, 2-h
    low0, _ = bracket(j0)
    _, high1 = bracket(j1)
    low2, high2 = bracket(2.)
    derivative = (iv.mpf(high1)**2-iv.mpf(low0)**2)/h+12*h
    assert derivative < 0
    uniform_derivative = ((iv.mpf(high1)+gap_shift)**2
                          -(iv.mpf(low0)-gap_shift)**2)/h+12*h
    assert iv.mpf(low0)>gap_shift and uniform_derivative<0
    print(f'lambda={numerator}/{denominator} xi={xi} M={m} h={h}',flush=True)
    print('infinite gap at J=2 in',low2,high2)
    print('upper bound for derivative of gap squared on [2-h,2]',float(derivative.b))
    print('upper bound throughout lambda interval',float(uniform_derivative.b),flush=True)
    energy = high2
    # The right endpoint is already inside the certified monotonic region.
    # Round each leftward advance down to the dyadic grid.
    scale = 2**48
    j = j1
    covered = 0
    while j > 0:
        lo, hi = energy, min(tail_lower-2*j-1e-10,energy+max(2e-8,2-j))
        assert lower_bound(j,energy)
        for _ in range(18):
            mid = (lo+hi)/2
            if lower_bound(j,mid):
                lo = mid
            else:
                hi = mid
        assert lo > energy
        jump = min(int(j*scale),math.floor((lo-energy)*scale/4))
        assert jump > 0 and iv.mpf(lo)-energy > 2*iv.mpf(jump)/scale+2*gap_shift
        j -= jump/scale
        covered += 1
    print('certified overlapping intervals covering [0,2-h]',covered)
    print('certified lambda radius',lambda_radius,flush=True)


def main():
    iv.dps = 45
    certify(103,40,1800,17,'1e-8')
    certify(51,20,7500,23,'1e-10')


if __name__ == '__main__':
    main()
