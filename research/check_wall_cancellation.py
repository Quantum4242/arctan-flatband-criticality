"""Independent Airy contour calculation, interval sign checks and chain holdouts."""
import math
from functools import lru_cache

from mpmath import iv
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import airy


iv.dps = 110


def airy_coeff(value, slope, order):
    coeff = [value, slope, 0 * value]
    for n in range(3, order + 1):
        coeff.append(coeff[n-3] / (n*(n-1)))
    return coeff


def product_coeff(factors, order):
    # The symmetric fourth-power equation applies to any polarized product.
    initial = [iv.mpf(1)] + [iv.mpf(0)]*4
    for factor in factors:
        initial = [sum(initial[k]*factor[m-k] for k in range(m+1))
                   for m in range(5)]
    a = initial
    for n in range(order-4):
        numerator = (20*n+30)*(n+2)*(n+1)*a[n+2]
        if n:
            numerator -= 64*n*a[n-1]
        a.append(numerator / math.prod(range(n+1, n+6)))
    return a


def poly(a, x):
    value = a[-1]
    for coefficient in reversed(a[:-1]):
        value = value*x + coefficient
    return value


def integ(a, x):
    return x*poly([v/(i+1) for i,v in enumerate(a)], x)


def error(scale):
    return iv.mpf([-1,1]) * iv.mpf(scale)


def gamma_third(j):
    # Substitute t=u**3, integrate the Taylor polynomial on [0,5].
    term = iv.mpf(1)
    total = term/j
    for n in range(1,551):
        term = -term*125/n
        total += term/(3*n+j)
    truncation = 3*5**j*abs(term)*125/(551*(3*551+j))
    tail = iv.exp(-125)/5**(3-j)
    return 3*5**j*total + iv.mpf([-1,1])*truncation + iv.mpf([0,1])*tail


@lru_cache()
def data():
    third = iv.mpf(1)/3
    a = 1/(3**(2*third)*gamma_third(2))
    ap = -1/(3**third*gamma_third(1))
    b, bp = iv.sqrt(3)*a, -iv.sqrt(3)*ap
    ai, bi = airy_coeff(a, ap, 84), airy_coeff(b, bp, 84)
    a4, a31 = iv.ln(3)/(24*iv.pi**2), 1/(24*iv.pi)
    h = [iv.mpc(y,x) for x,y in zip(ai,bi)]
    k = [iv.mpc(y,-x) for x,y in zip(ai,bi)]
    return ai,bi,a4,a31,product_coeff([h]*3+[k],84),product_coeff([h]*4,84)


def wall(tau):
    ai,bi,a4,a31,p31,p4 = data()
    # |tau| <= 1. The derivative tail is bounded separately in the note.
    small = error('1e-15')
    a,b = poly(ai,tau)+small, poly(bi,tau)+small
    ap,bp = (poly([i*v for i,v in enumerate(p) if i],tau)+small for p in (ai,bi))
    mod2 = a*a+b*b
    unit2 = iv.mpc(b,-a)**2/mod2
    rot4 = unit2*unit2
    complex_error = iv.mpc(small,small)
    i31 = 8*iv.mpc(-a4,a31) + integ(p31,tau) + complex_error
    i4 = -16*a4 + integ(p4,tau) + complex_error
    dp = -1/(iv.pi*mod2)
    dpp = -2*dp*(a*ap+b*bp)/mod2
    s = (-unit2*i31 + rot4*i4/2).imag
    cp = dp*s
    cpp = dpp*s + 2*dp**2*(unit2*i31-rot4*i4).real
    g = 9*dp**2/20 - iv.mpf(8)/15*iv.pi**2*tau**2*cp
    gp = 9*dp*dpp/10 - iv.mpf(8)/15*iv.pi**2*(2*tau*cp+tau**2*cpp)
    return g,gp,cp


def float_bounds(interval):
    return (math.nextafter(float(interval.a), -math.inf),
            math.nextafter(float(interval.b), math.inf))


def contour_float(tau, cutoff=None):
    a,_,b,_ = airy(tau)
    phase = (b-1j*a)/math.hypot(b,a)
    def integrate(f, lo, hi):
        return quad(f,lo,hi,epsabs=5e-15,epsrel=4e-14)[0]
    def ai4(x):
        return airy(x)[0]**4
    def ai3bi(x):
        ai,_,bi,_ = airy(x)
        return ai**3*bi
    a4 = math.log(3)/(24*math.pi**2) if cutoff is None else integrate(ai4,0,12)
    a31 = 1/(24*math.pi) if cutoff is None else integrate(ai3bi,0,12)
    i31, i4 = 8*complex(-a4,a31), -16*a4
    def phi(x):
        ai,_,bi,_ = airy(x)
        return phase*complex(bi,ai)
    cp_integral = (-phase**2*i31 + phase**4*i4/2).imag
    cp_integral -= integrate(lambda x: 4*phi(x).imag**3*phi(x).real,0,tau)
    dp = -1/(math.pi*(a*a+b*b))
    cp = dp*cp_integral
    g = 9/20*dp**2-8/15*math.pi**2*tau**2*cp
    def mod4(r):
        ai,_,bi,_ = airy(-r)
        return (ai*ai+bi*bi)**2
    if cutoff is None:
        gamma_e = 0.5772156649015328606
        base = (4*gamma_e+12*math.log(2)-2*math.log(3))/(6*math.pi**2)
    else:
        base = integrate(mod4,0,1)
        base += integrate(lambda r: mod4(r)-1/(math.pi**2*r),1,cutoff)
        base -= 5/(48*math.pi**2*cutoff**3)
    c = (3/8*base - (phase**2*i31).real/2 + (phase**4*i4).real/8
         + integrate(lambda x: phi(x).imag**4,0,tau))
    return g,c


def main():
    for tau in ('.53','.6','.68'):
        print('certified G',tau,float_bounds(wall(iv.mpf(tau))[0]),flush=True)
    root = brentq(lambda t:contour_float(t)[0],0.6,0.68,xtol=1e-14)
    # Exact decimal endpoints enclose the root; the floating solve only proposes them.
    lo,hi = f'{root-2e-10:.10f}',f'{root+2e-10:.10f}'
    left,right = wall(iv.mpf(lo))[0],wall(iv.mpf(hi))[0]
    slope = wall(iv.mpf(['.600','.605']))[1]
    assert left > 0 and right < 0 and slope < 0
    print('certified root bracket',lo,hi,'endpoint signs',float_bounds(left),float_bounds(right))
    print('certified derivative on [.600,.605]',float_bounds(slope),flush=True)
    root_ipr = brentq(lambda t:contour_float(t)[0]-t/8,0,.6,xtol=1e-14)
    ilo,ihi = (f'{v:.10f}' for v in (root_ipr-2e-10,root_ipr+2e-10))
    def ipr_sign(x):
        t = iv.mpf(x)
        return wall(t)[0]-t/8
    assert ipr_sign(ilo)>0 and ipr_sign(ihi)<0
    print('certified reduced IPR root',ilo,ihi,'signs of G-tau/8',
          float_bounds(ipr_sign(ilo)),float_bounds(ipr_sign(ihi)),flush=True)
    from check_ipr_constant import moments, wall_amplitude
    xi = 2.75
    c0 = 4*xi/math.pi
    for tau in (root_ipr,.53,root,.68):
        g_target,c_wall = contour_float(tau)
        ai,_,bi,_ = airy(tau)
        a_wall = -4*c0**(-1/6)/(math.pi**2*(ai**2+bi**2))
        f_target = 16/math.pi**2*(g_target-tau/8)
        print(f'xi={xi} tau={tau:.12f} G={g_target:+.9f} C={c_wall:+.12f} '
              f'F={f_target:+.9f} deltaC_exact_minus_cut64={c_wall-contour_float(tau,64)[1]:+.2e}',flush=True)
        for m in (850_013,6_800_117,54_401_063,435_208_507):
            mu = (m*c0)**(-1/3)
            eps = (1+tau*mu)*c0/(2*m+1)
            coupling = 4*(1+eps)/math.pi
            c = coupling*xi
            turn = xi/math.tan(math.pi*eps/(2*(1+eps)))
            ell = ((turn**2+xi**2)/c)**(1/3)
            s2,s4 = moments(m,coupling,eps,xi)
            observed = (c*s4*wall_amplitude(m,xi,turn,ell)**4/turn**2
                        -3/8*(math.log(turn/ell)-1)-math.pi**2*c_wall)/mu
            lipr = (m+0.5)*s4/s2**2
            reduced = lipr*(1+a_wall*m**(-1/6))**2/(1+tau*mu)
            f_observed = (reduced-(2*math.log(m*c0)-6)/math.pi**2-16*c_wall)/mu
            print(f'M={m} extracted={observed:+.9f} error={observed-g_target:+.9f} '
                  f'F_extracted={f_observed:+.9f} F_error={f_observed-f_target:+.9f}',flush=True)

    constant = 2*0.5772156649015328606+6*math.log(2)-3
    print(f'localized-side intercept prediction={constant:.12f}',flush=True)
    for xi in (.9,7.25):
        c0 = 4*xi/math.pi
        for turn in (130_003,2_080_091,33_281_513):
            angle = math.atan(xi/turn)
            eps = angle/(math.pi/2-angle)
            coupling = (4/math.pi)*(1+eps)
            ell = ((turn**2+xi**2)/(coupling*xi))**(1/3)
            estimates = []
            for scales in (12,18):
                cutoff = math.ceil(turn+scales*ell)
                s2,s4 = moments(cutoff,coupling,eps,xi)
                ipr = s4/(2*s2**2)
                estimates.append(math.pi**2*(turn+.5)*ipr-math.log(c0*turn))
            print(f'xi={xi} T={turn} intercept={estimates[1]:.9f} '
                  f'error={estimates[1]-constant:+.8g} '
                  f'cutoff_difference={estimates[1]-estimates[0]:+.3g}',flush=True)


if __name__ == '__main__':
    main()
