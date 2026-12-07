"""Check the predicted first correction to the discrete half-chain mass."""
import math

from arctan_airylayer_repro import HAS_NUMBA, airy, np

if HAS_NUMBA:
    from numba import njit
else:
    def njit(function):
        return function


@njit
def half_mass(M, g, xi):
    y_next, y = 0.0, 1.0
    total = 1.0
    for n in range(M, 0, -1):
        y_next, y = y, g*math.atan(n/xi)*y-y_next
        total += y*y
    return total-0.5*y*y


def main():
    xi = 5.0
    c0 = 4*xi/math.pi
    nodes, weights = np.polynomial.legendre.leggauss(32)
    nodes, weights = (nodes+1)/2, weights/2
    for tau in (-2., 0., 2.):
        ai, _, bi, _ = airy(tau)
        D = -1/(math.pi**2*(ai*ai+bi*bi))
        print(f"tau={tau:g} predicted D={D:.9f}")
        for M in (1_000_000, 10_000_000, 100_000_000, 200_000_000):
            alpha = 1+tau/(c0*M)**(1/3)
            eps = alpha*c0/(2*M+1)
            g = (4/math.pi)*(1+eps)
            T = xi/math.tan(math.pi*eps/(2*(1+eps)))
            ell = ((T*T+xi*xi)/(g*xi))**(1/3)
            wall = (M+1-T)/ell
            aw, _, bw, _ = airy(wall)
            # The absolute wall derivative of Phi is 1/(pi*hypot(Ai,Bi)).
            wall_scale = 1/(math.sqrt(math.pi*ell)*math.hypot(aw,bw))
            raw_mass = half_mass(M,g,xi)
            mass = raw_mass*wall_scale**2
            bulk = math.pi*M**1.5/(4*math.sqrt(c0))
            inferred = (mass-bulk)/(math.pi*ell**2)
            beta = T*T/(T*T+xi*xi)
            u = (ell/T)*wall
            outer = u*nodes[:,None]**2*nodes
            profile = (1/(1+beta*(2*outer+outer**2)))@weights
            H = (3*((nodes**2*np.sqrt(profile))@weights))**(2/3)
            F = (1/(1+beta*(2*u*nodes+(u*nodes)**2)))@weights
            zeta_prime = math.sqrt(F/H)
            aw,_,bw,_ = airy(wall*H)
            normalized_mass = raw_mass*zeta_prime/(math.pi*ell*(aw*aw+bw*bw))
            raw_bulk = math.pi*T**1.5/(4*math.sqrt(g*xi))
            centered = (normalized_mass-raw_bulk)/(math.pi*ell**2)
            print(f"M={M:>9} inferred D={inferred:+.9f} residual={inferred-D:+.5g}"
                  f" centered D={centered:+.9f}")


if __name__ == "__main__":
    main()

