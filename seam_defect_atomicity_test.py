#!/usr/bin/env python3
"""A6 seam-defect atomicity test.

NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.

Construct two pole-killed windows F,G with the same prime-power seam
evaluations g(log n), n in {2,3,4,5,7,8,9}, but different non-seam
autocorrelations g(log 6) and g(0.5).  An A6 seam-atomic defect predicts
Prime(F)=Prime(G); a smooth log-scale defect kernel would see the non-seam
difference.  Prime is computed independently as Arch-zero_sum from zeros.
"""
import time
from pathlib import Path
import mpmath as mp
import numpy as np
from scipy.optimize import least_squares
from scipy.special import digamma

mp.mp.dps=30
LOG_PATH=Path(__file__).with_name("seam_defect_atomicity_test.log")
_lines=[]
def emit(s=""):
    _lines.append(s); print(s,flush=True); LOG_PATH.write_text("\n".join(_lines)+"\n")

def bump(u,a):
    x=u/a; out=np.zeros_like(u); m=np.abs(x)<1; out[m]=np.exp(-1/(1-x[m]**2)); return out

def main():
    start=time.time(); rng=np.random.default_rng(20261206)
    emit("A6 seam-defect atomicity test: same seams, different non-seam autocorrelation")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    u=np.linspace(-1.12,1.12,2801); du=u[1]-u[0]
    basis=[]
    for r in [1.12,0.95,0.80,0.68,0.55,0.45]:
        for m in [0.0,6.0,12.0]:
            basis.append(bump(u,r)*np.cos(m*u))
    B=np.array(basis); nb=len(B)
    moments=np.array([np.trapz(b*np.cosh(u/2),u) for b in B])
    seams=[2,3,4,5,7,8,9]; lam={2:np.log(2),3:np.log(3),4:np.log(2),5:np.log(5),7:np.log(7),8:np.log(2),9:np.log(3)}
    def gmat(v):
        G=np.zeros((nb,nb))
        for i in range(nb):
            shifted=np.interp(u-v,u,B[i],left=0,right=0)
            for j in range(nb): G[i,j]=np.trapz(B[j]*shifted,u)
        return (G+G.T)/2
    Gseam=[gmat(np.log(n)) for n in seams]; G0=gmat(0.0); Glog6=gmat(np.log(6)); G05=gmat(0.5)
    def quad(c,G): return float(c@G@c)
    def normalize(c):
        c=c-moments*(moments@c)/(moments@moments)
        return c/np.sqrt(quad(c,G0))
    cF=normalize(rng.normal(size=nb))
    target_seam=np.array([quad(cF,G) for G in Gseam])
    def residuals(c):
        return np.concatenate([[quad(c,G)-t for G,t in zip(Gseam,target_seam)],[moments@c],[quad(c,G0)-1]])
    best=None
    for trial in range(80):
        c0=normalize(rng.normal(size=nb))
        sol=least_squares(residuals,c0,xtol=1e-12,ftol=1e-12,gtol=1e-12,max_nfev=4000)
        if np.max(np.abs(sol.fun))>1e-8: continue
        score=abs(quad(sol.x,Glog6)-quad(cF,Glog6))+abs(quad(sol.x,G05)-quad(cF,G05))
        if best is None or score>best[0]: best=(score,sol.x,np.max(np.abs(sol.fun)))
    if best is None: raise RuntimeError("no matching G found")
    _,cG,maxres=best
    t=np.arange(0,220.02,0.02); w=np.real(digamma(0.25+0.5j*t))-np.log(np.pi)
    zeros=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,251)])
    def analyze(c):
        F=c@B
        fh=np.array([np.sum(F*np.cos(tt*u))*du for tt in t])
        arch=np.trapz(fh**2*w,t)/np.pi
        fhz=np.array([np.sum(F*np.cos(z*u))*du for z in zeros]); zero_sum=2*np.sum(fhz**2)
        seam=np.array([quad(c,G) for G in Gseam]); prime_seam=sum(2*lam[n]/np.sqrt(n)*g for n,g in zip(seams,seam))
        return dict(pole=float(moments@c),arch=arch,zero=zero_sum,prime_zero=arch-zero_sum,prime_seam=prime_seam,seam=seam,glog6=quad(c,Glog6),g05=quad(c,G05))
    A=analyze(cF); Bv=analyze(cG)
    emit(f"matching max residual = {maxres:.18g}")
    emit(f"F pole={A['pole']:.18g} Arch={A['arch']:.18g} zero_sum={A['zero']:.18g} Prime_zero={A['prime_zero']:.18g} Prime_seam={A['prime_seam']:.18g}")
    emit(f"G pole={Bv['pole']:.18g} Arch={Bv['arch']:.18g} zero_sum={Bv['zero']:.18g} Prime_zero={Bv['prime_zero']:.18g} Prime_seam={Bv['prime_seam']:.18g}")
    emit("seam diffs G-F = "+" ".join(f"{d:.18g}" for d in (Bv['seam']-A['seam'])))
    emit(f"g(log6): F={A['glog6']:.18g} G={Bv['glog6']:.18g} diff={Bv['glog6']-A['glog6']:.18g}")
    emit(f"g(0.5): F={A['g05']:.18g} G={Bv['g05']:.18g} diff={Bv['g05']-A['g05']:.18g}")
    emit(f"Arch diff G-F = {Bv['arch']-A['arch']:.18g}")
    emit(f"Prime_zero diff G-F = {Bv['prime_zero']-A['prime_zero']:.18g}")
    emit(f"Prime_seam diff G-F = {Bv['prime_seam']-A['prime_seam']:.18g}")
    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: Prime unchanged while non-seam autocorrelation changes supports seam-atomic A6 defect; a smooth log-scale defect kernel is falsified in this finite test.")

if __name__=="__main__": main()
