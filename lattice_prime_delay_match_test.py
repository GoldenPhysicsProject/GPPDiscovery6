#!/usr/bin/env python3
"""Heart lattice prime-delay matching test.

NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.

Heart #776 prime delay (Re s=1): Dp(tau) = -2 sum Lambda(n) n^-1 cos(tau log n).
Its tau-transform pairing on a window F is Q(F)=sum -2 Lambda(n)/n g(log n).
The e_corr window prime term is Prime(F)=sum 2 Lambda(n)/sqrt(n) g(log n).
Direct matching would need one constant c with Prime=c*Q for all windows.
Per seam the ratio is -sqrt(n), which differs for n=2 and n=3, so direct
matching fails.  Half-density transport multiplies seam n by -sqrt(n)
(e^{v/2} at v=log n) and then matches by construction on finite seams.
"""
import time
from pathlib import Path
import numpy as np
from scipy.special import digamma
import mpmath as mp

mp.mp.dps=30
LOG_PATH=Path(__file__).with_name("lattice_prime_delay_match_test.log")
_lines=[]
def emit(s=""):
    _lines.append(s); print(s,flush=True); LOG_PATH.write_text("\n".join(_lines)+"\n")

def bump(u,a):
    x=u/a; out=np.zeros_like(u); m=np.abs(x)<1; out[m]=np.exp(-1/(1-x[m]**2)); return out

def main():
    start=time.time()
    emit("Heart lattice prime-delay matching test")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    u=np.linspace(-1.12,1.12,4001); du=u[1]-u[0]
    def pole_killed(a,b=0.45):
        F=bump(u,a); G=bump(u,b)
        c=np.trapz(F*np.cosh(u/2),u)/np.trapz(G*np.cosh(u/2),u)
        return F-c*G
    def gval(F,v):
        return np.trapz(F*np.interp(u-v,u,F,left=0,right=0),u)
    seams=[2,3,4,5,7,8,9]; lam={2:np.log(2),3:np.log(3),4:np.log(2),5:np.log(5),7:np.log(7),8:np.log(2),9:np.log(3)}
    t=np.arange(0,220.02,0.02); w=np.real(digamma(0.25+0.5j*t))-np.log(np.pi)
    zeros=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,251)])
    for a in [0.68,1.12]:
        F=pole_killed(a); active=[n for n in seams if np.log(n)<2*a]
        g={n:gval(F,np.log(n)) for n in active}
        prime=sum(2*lam[n]/np.sqrt(n)*g[n] for n in active)
        q=sum(-2*lam[n]/n*g[n] for n in active)
        transported=sum(-np.sqrt(n)*(-2*lam[n]/n*g[n]) for n in active)
        fh=np.array([np.sum(F*np.cos(tt*u))*du for tt in t]); arch=np.trapz(fh**2*w,t)/np.pi
        fhz=np.array([np.sum(F*np.cos(z*u))*du for z in zeros]); zero=2*np.sum(fhz**2)
        emit(f"a={a} seams={active}")
        emit("g(log n): "+" ".join(f"{n}:{g[n]:.18g}" for n in active))
        emit(f"Prime(F)={prime:.18g} Q_lattice(F)={q:.18g} ratio Prime/Q={prime/q:.18g}")
        emit(f"transported Q={transported:.18g} diff Prime-transported={prime-transported:.18g}")
        emit(f"Arch={arch:.18g} zero_sum={zero:.18g} Arch-zero_sum={arch-zero:.18g}")
    emit("per-seam ratios Prime/Q: n=2 -> -sqrt(2), n=3 -> -sqrt(3); no single constant matches both seams.")
    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: direct tau-transform matching fails; lattice prime delay matches e_corr prime term only after half-density seam transport e^{v/2}.")

if __name__=="__main__": main()
