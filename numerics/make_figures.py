"""Generate vector figures for both manuscripts. Markers are either recomputed
finite-chain values or parsed from the unchanged source logs (see captions).
All energies are in units of the original square-lattice hopping."""
from pathlib import Path
import re, csv
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.linalg import eigh_tridiagonal
from scipy.integrate import quad
from scipy.special import airy
from matplotlib.ticker import MaxNLocator
P=Path(__file__).resolve().parents[1]; R=P/'research'; F=P/'figures'; D=P/'numerics'
F.mkdir(exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Serif','mathtext.fontset':'stix','font.size':10,'axes.labelsize':11,'axes.titlesize':11,'axes.linewidth':.8,'xtick.direction':'in','ytick.direction':'in','legend.fontsize':8.5,'legend.frameon':False,'pdf.fonttype':42,'ps.fonttype':42,'figure.dpi':160})
colors=['#176D86','#BD6037','#59449A','#33806A']; xi=5.; c0=4*xi/np.pi; lc=8/np.pi

def save(fig,name):
    fig.savefig(F/(name+'.pdf'),bbox_inches='tight',pad_inches=.05,metadata={'Creator':'Matplotlib; reproducible numerical figures','Author':None});plt.close(fig)
def panel(ax,l): ax.text(.025,.96,l,ha='left',va='top',transform=ax.transAxes,fontweight='bold',fontsize=11,bbox={'facecolor':'white','edgecolor':'none','alpha':.8,'pad':1})
def write(name,header,rows):
    with open(D/name,'w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)
def eig(M,lam,J,j,vec=False):
    n=np.arange(-M,M+1,dtype=float)
    return eigh_tridiagonal(lam*np.arctan(n/xi),np.full(2*M,-J),select='i',select_range=(M+j,M+j),eigvals_only=not vec,check_finite=False)
# Fig 1: lattice geometry, exact threshold in k.
fig,ax=plt.subplots(1,2,figsize=(7.1,3.05),gridspec_kw={'width_ratios':[1,1.2]},layout='constrained')
a=ax[0]; grid=np.arange(-3,4)
for i in grid:
    a.plot([grid[0],grid[-1]],[i,i],color='.78',lw=.7,zorder=1);a.plot([i,i],[grid[0],grid[-1]],color='.78',lw=.7,zorder=1)
x,y=np.meshgrid(grid,grid);p=a.scatter(x,y,c=np.arctan((x+y)/xi),cmap='coolwarm',s=29,vmin=-1,vmax=1,edgecolors='white',linewidths=.3,zorder=3)
a.annotate('',xy=(2.6,2.6),xytext=(.25,.25),arrowprops={'arrowstyle':'->','lw':1.6,'color':'#222222'});a.text(2.25,2.55,'$z$',ha='right');a.annotate('',xy=(-2.5,2.5),xytext=(-.25,.25),arrowprops={'arrowstyle':'->','lw':1.5,'color':'#222222'});a.text(-2.05,2.55,r'$\eta$',ha='left');a.set(xlabel='$n_1$',ylabel='$n_2$',aspect='equal',xlim=(-3.5,3.5),ylim=(-3.5,3.5));a.set_xticks([-3,0,3]);a.set_yticks([-3,0,3]);fig.colorbar(p,ax=a,fraction=.05,pad=.05,label='$V/\\lambda$');panel(a,'(a)')
a=ax[1];k=np.linspace(-np.pi,np.pi,801);thr=np.abs(np.cos(k/2));a.fill_between(k/np.pi,thr,1.4,color='#DCEBE9');a.fill_between(k/np.pi,0,thr,color='#F8E7DC');a.plot(k/np.pi,thr,color='#22556C',lw=2);a.axhline(1,color='.3',ls='--',lw=.8);a.text(0,1.22,r'$0\in\sigma_p$',ha='center');a.text(0,.37,r'$0\notin\sigma_p$',ha='center');a.set(xlabel='$k/\\pi$',ylabel='$\\lambda/\\lambda_*$',xlim=(-1,1),ylim=(0,1.4));panel(a,'(b)');save(fig,'01_model')
# Fig 2: exact finite chain profiles, coarse-grained position density
fig,ax=plt.subplots(1,2,figsize=(7.1,2.65),layout='constrained');M=1200;n=np.arange(-M,M+1);rows=[]
for i,eps in enumerate([-.07,0,.015]):
    E,v=eig(M,lc*(1+eps),2,0,True);prob=v[:,0]**2
    ax[0].plot(n,prob*(2*M+1),lw=.75,color=colors[i],label=rf'$\epsilon={eps:g}$');rows.extend(zip([eps]*len(n),n,prob))
ax[0].set(xlabel='$z$',ylabel='$L|\\psi_z|^2$',xlim=(-M,M));ax[0].legend(loc='upper right');panel(ax[0],'(a)');write('figure02_profiles.csv',['epsilon','z','probability'],rows)
T=1600;lam=4/np.arctan(T/xi);M=4*T;n=np.arange(-M,M+1);E,v=eig(M,lam,2,0,True);prob=v[:,0]**2;bins=np.linspace(0,1.2,51);mass,_=np.histogram(abs(n)/T,bins=bins,weights=prob);ctr=(bins[1:]+bins[:-1])/2;ax[1].stairs(mass/np.diff(bins),bins,color=colors[0],lw=1.3,label=rf'$T={T}$');u=np.linspace(.0001,.994,600);ax[1].plot(u,2/np.pi*np.sqrt(u/(1-u)),color=colors[1],ls='--',lw=1.4,label=r'$2\sqrt{u/(1-u)}/\pi$');ax[1].set(xlabel='$u=|z|/T$',ylabel='$\\rho(u)$',xlim=(0,1.2),ylim=(0,7));ax[1].legend(loc='upper left');panel(ax[1],'(b)');write('figure02_position_density.csv',['u_left','u_right','mass'],zip(bins[:-1],bins[1:],mass));save(fig,'02_profiles')
# Fig 3: IPR at fixed alpha, and archived exact intercept convergence
fig,ax=plt.subplots(1,2,figsize=(7.1,2.7),layout='constrained');rows=[]
def scale(a):
    I=quad(lambda v:np.sqrt(v/(1-a*v)),0,1)[0];Q=quad(lambda v:v/(1-a*v),0,1)[0];return 3*Q/(2*I*I)
a=np.linspace(-3,.94,230);ax[0].plot(a,[scale(t) for t in a],color=colors[0],label='limit',lw=1.6)
for M,mk in [(500,'o'),(4000,'s')]:
    aa=np.array([-3,-1,0,.4,.7,.9]);p=[]
    for t in aa:
        _,v=eig(M,lc*(1+t*c0/(2*M+1)),2,0,True);p.append((2*M+1)*np.sum(v[:,0]**4))
    ax[0].plot(aa,p,ls='none',marker=mk,ms=4,mfc='white',label=f'$L={2*M+1}$');rows.extend(zip([M]*len(aa),aa,p,[scale(t) for t in aa]))
ax[0].plot([0],[27/16],marker='x',color='k');ax[0].set(xlabel='$\\alpha$',ylabel='$L P_2$',xlim=(-3.1,1));ax[0].legend();panel(ax[0],'(a)');write('figure03_finite_ipr.csv',['M','alpha','L_IPR','asymptotic'],rows)
rows=[]
for line in (R/'wall-cancellation-output.txt').read_text().splitlines():
    m=re.match(r'xi=([\d.]+) T=(\d+) intercept=([\d.]+) error=([+\-\d.e]+)',line)
    if m: rows.append(tuple(map(float,m.groups())))
for i,width in enumerate(sorted({v[0] for v in rows})):
    q=np.array([v for v in rows if v[0]==width]);ax[1].loglog(q[:,1],abs(q[:,3]),'o-',ms=4,color=colors[i],label=rf'$\xi={width:g}$')
ax[1].set(xlabel='$T$',ylabel=r'$|I_T-I_\infty|$');ax[1].legend();panel(ax[1],'(b)');write('figure03_intercept.csv',['xi','T','intercept','signed_error'],rows);save(fig,'03_ipr')
# Fig 4: normalized Airy wall functions and archived wall expansion residuals
fig,ax=plt.subplots(1,2,figsize=(7.1,2.65),layout='constrained');rows=[]
for i,t in enumerate([-2,0,2]):
    x=np.linspace(-9,t,700);A,_,B,_=airy(x);at,_,bt,_=airy(t);phi=(bt*A-at*B)/np.hypot(at,bt);ax[0].plot(x,phi,color=colors[i],label=rf'$\tau={t}$');ax[0].plot(t,0,marker='o',ms=3,color=colors[i]);rows.extend(zip([t]*len(x),x,phi))
ax[0].axhline(0,color='.75',lw=.6);ax[0].set(xlabel='$x$',ylabel='$\\Phi_\\tau(x)$');ax[0].legend(loc='lower left',ncol=1);panel(ax[0],'(a)');write('figure04_airy.csv',['tau','x','phi'],rows)
rows=[];t=None
for l in (R/'wall-second-order-holdout.txt').read_text().splitlines():
    m=re.match(r'tau=([+\-\d.]+)',l)
    if m:t=float(m[1]);continue
    m=re.match(r'M=\s*(\d+) j=1 actual=([\d.]+) first_err=([+\-\d.e]+) second_err=([+\-\d.e]+)',l)
    if m:rows.append((t,*map(float,m.groups())))
for i,t in enumerate(sorted({v[0] for v in rows})):
    q=np.array([v for v in rows if v[0]==t]);ax[1].loglog(q[:,1],np.abs(q[:,3]),'--o',color=colors[i],ms=3,label=rf'$\tau={t:g}$');ax[1].loglog(q[:,1],np.abs(q[:,4]),'-s',color=colors[i],ms=3)
ax[1].set(xlabel='$M$',ylabel='absolute error in $r_1$');ax[1].legend();panel(ax[1],'(b)');write('figure04_wall_energy.csv',['tau','M','actual','first_error','second_error'],rows);save(fig,'04_airy_wall')
# Fig 5: first spectral gap and fourth-order correction from archive
rows=[]
for l in (R/'coulomb-pinning-output.txt').read_text().splitlines():
    m=re.match(r'xi=([\d.]+) d=([\d.e\-]+) M=(\d+) coefficient=([+\-\d.]+) theory=([+\-\d.]+) error=([+\-\d.e]+)',l)
    if m:rows.append(tuple(map(float,m.groups())))
# log displays d rounded; restore exact script inputs in the order used.
for i,q in enumerate(rows): rows[i]=(q[0],[4e-4,5e-5,6.25e-6,7.8125e-7][i%4],*q[2:])
fig,ax=plt.subplots(1,2,figsize=(7.1,2.65),layout='constrained')
for i,width in enumerate(sorted({v[0] for v in rows})):
    q=np.array([v for v in rows if v[0]==width]);d=q[:,1];lead=np.pi/width*d**1.5;E=lead*(1+q[:,3]*d);lab=rf'$\xi={width:g}$';ax[0].loglog(d,E,'o',color=colors[i],ms=4,label=lab);ax[0].loglog(d,lead,'-',color=colors[i],lw=.9);ax[1].loglog(d,abs(q[:,3]-q[:,4]),'o-',color=colors[i],ms=4,label=lab)
ax[0].set(xlabel='$d$',ylabel='$\\Delta$');ax[0].legend();panel(ax[0],'(a)');ax[1].set(xlabel='$d$',ylabel='$|C_{\\rm num}-C_{\\rm th}|$');ax[1].legend();panel(ax[1],'(b)');write('figure05_coulomb.csv',['xi','d','M','C_num','C_th','printed_error'],rows);save(fig,'05_gap')
# Fig 6: transverse scaling: solve original finite chain for j=1,2,3 at T=500
fig,ax=plt.subplots(1,2,figsize=(7.1,2.65),layout='constrained');T=500;lam=4/np.arctan(T/xi);delta=lam/lc-1;Estar=8*np.sqrt(2)/c0*delta**1.5;M=4*T;kk=np.linspace(-2.5,2.5,61);rows=[]
for j in [1,2,3]:
    theory=j*(1+kk**2/8)**1.5;ax[0].plot(kk,theory,color=colors[j-1],lw=1.3,label=rf'$j={j}$');sample=kk[::5];v=[eig(M,lam,2*np.cos(k*np.sqrt(delta)/2),j)[0]/Estar for k in sample];ax[0].plot(sample,v,ls='none',marker='o',mfc='white',mec=colors[j-1],ms=3.4);rows.extend(zip([j]*len(sample),sample,v))
ax[0].set(xlabel='$\\kappa=k/\\sqrt{\\delta}$',ylabel='$E_j/E_*$',ylim=(0.7,7.3));ax[0].legend();panel(ax[0],'(a)');write('figure06_dispersion.csv',['j','kappa','E_over_Estar'],rows)
x=np.linspace(.8,4.1,650);lim=np.array([sum(np.sqrt(8*((t/j)**(2/3)-1)) for j in range(1,int(np.ceil(t))) if j<t)/np.pi for t in x]);ax[1].plot(x,lim,color=colors[0],lw=1.7,label='limit');rows=[]
for l in (R/'2d-spectral-scaling-output.txt').read_text().splitlines():
    m=re.match(r'T=\s*(\d+) x=([\d.]+) count=([\d.]+) target=([\d.]+)',l)
    if m:rows.append(tuple(map(float,m.groups())))
for i,T in enumerate(sorted({q[0] for q in rows})):
    q=np.array([q for q in rows if q[0]==T]);ax[1].plot(q[:,1],q[:,2],ls='none',marker=['o','s','^'][i],ms=4,mfc='white',label=f'$T={int(T)}$')
ax[1].set(xlabel='$x=E/E_*$',ylabel='$N_\\delta(x)/\\sqrt{\\delta}$',xlim=(.8,4.1));ax[1].legend(loc='upper left');panel(ax[1],'(b)');write('figure06_count.csv',['T','x','count_scaled','limit'],rows);save(fig,'06_transverse')
print('Generated six two-panel vector figures and CSV data.')
