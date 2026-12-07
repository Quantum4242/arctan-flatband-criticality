"""Numerically integrate the positive low-energy spectral weight over k."""
import math

import numpy as np
from scipy.integrate import quad, simpson
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq

from check_local_amplitude import critical_center


def main():
    xi = 5.
    c0 = 4*xi/math.pi
    w0 = critical_center(4_000_000,xi)
    weight_coeff = 2*math.sqrt(2)*abs(w0)**2/(math.pi**2*c0)
    for T in (500,2000,8000):
        lam = 4/math.atan(T/xi)
        d = math.pi*lam/8-1
        energy_scale = 8*math.sqrt(2)/c0*d**1.5
        M = 4*T
        diagonal = lam*np.arctan(np.arange(-M,M+1,dtype=float)/xi)
        off = -2*np.ones(2*M)

        def state(kappa, j, vectors):
            return eigh_tridiagonal(diagonal,off*math.cos(kappa*math.sqrt(d)/2),
                                    select="i",select_range=(M+j,M+j),
                                    eigvals_only=not vectors,check_finite=False)

        for x in (1.25,2.5):
            count, count_ref, mass, mass_ref, mass_osc = 0.,0.,0.,0.,0.
            for j in range(1,math.ceil(x)):
                endpoint_ref = math.sqrt(8*((x/j)**(2/3)-1))
                root = brentq(lambda k: state(k,j,False)[0]/energy_scale-x,
                              0.,endpoint_ref*1.3)
                count += root/math.pi
                count_ref += endpoint_ref/math.pi
                nodes = np.linspace(0.,root,81)
                values = []
                for k in nodes:
                    _,vec = state(k,j,True)
                    values.append(vec[M,0]**2)
                mass += math.sqrt(d)/math.pi*simpson(values,x=nodes)/d**2
                mass_ref += weight_coeff*quad(lambda k:(1+k*k/8)**1.5,0.,endpoint_ref)[0]
                turns = xi*np.tan(4*np.cos(nodes*np.sqrt(d)/2)/lam)
                phase = np.pi*np.sqrt(c0*turns)/2 + np.pi/4 + j*np.pi/2 - np.angle(w0)
                predicted = 2*np.sqrt(c0)/np.pi * turns**(-1.5) * abs(w0)**2 * np.sin(phase)**2
                mass_osc += math.sqrt(d)/math.pi*simpson(predicted,x=nodes)/d**2
            print(f"T={T:4} x={x:g} count={count:.8f} target={count_ref:.8f}"
                  f" weight={mass:.8f} oscillatory={mass_osc:.8f} target={mass_ref:.8f}")


if __name__ == "__main__":
    main()

