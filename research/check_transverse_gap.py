"""Numerical checks of the transverse gap profile, using index selection."""
import math

import numpy as np
from scipy.linalg import eigh_tridiagonal


def main():
    xi = 5.0
    c0 = 4*xi/math.pi
    for T in (1000,4000,16000):
        lam = 4/math.atan(T/xi)
        delta = math.pi*lam/8-1
        M = 4*T
        diag = lam*np.arctan(np.arange(-M,M+1,dtype=float)/xi)
        index = (M+1,M+1)
        off = -2*np.ones(2*M)
        vals, vec = eigh_tridiagonal(diag,off,select="i",select_range=index,
                                    check_finite=False)
        gap0 = vals[0]
        v = vec[:,0]
        minus_derivative = 2*np.dot(v[1:],v[:-1])
        print(f"T={T:g} delta={delta:.6g} scaled_minus_dJ={minus_derivative*math.sqrt(c0*T)/6:.8f}")
        for kappa in (0.01,0.1,0.5,1.,2.,4.):
            k = kappa*math.sqrt(delta)
            gap = eigh_tridiagonal(diag,off*math.cos(k/2),select="i",
                                    select_range=index,eigvals_only=True,
                                    check_finite=False)[0]
            print(f" kappa={kappa:g} ratio={gap/gap0:.9f} limit={(1+kappa*kappa/8)**1.5:.9f}")


if __name__ == "__main__":
    main()

