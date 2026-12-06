#!/usr/bin/env python3
"""Zeros-as-cancellations crossing test.

NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.

N(T)=theta(T)/pi+1+S(T).  Replace S(T) by the raw finite prime-power ledger
S_x(T)=-(1/pi) sum_{n<=x} Lambda(n)/(sqrt(n) log n) sin(T log n)
       =-(1/pi) sum_{p^k<=x} sin(T k log p)/(k p^(k/2)),
and ask whether integer crossings of N_x(T) track the first zeta zeros.
"""
import time
from pathlib import Path
import mpmath as mp
import numpy as np

mp.mp.dps = 30
LOG_PATH = Path(__file__).with_name("seam_carry_zero_crossings.log")
_lines=[]
def emit(s=""):
    _lines.append(s); print(s, flush=True); LOG_PATH.write_text("\n".join(_lines)+"\n")

def prime_power_terms(x):
    sieve=np.ones(x+1,dtype=bool); sieve[:2]=False
    for i in range(2,int(x**0.5)+1):
        if sieve[i]: sieve[i*i:x+1:i]=False
    primes=np.nonzero(sieve)[0]
    ns=[]; cs=[]
    for p in primes:
        n=int(p); k=1
        while n<=x:
            ns.append(n); cs.append(1.0/(k*(p**(k/2))))
            k+=1; n*=int(p)
    return np.array(ns,dtype=float), np.array(cs)

def theta(T):
    return float(mp.im(mp.loggamma(mp.mpf('0.25')+0.5j*T)) - T/2*mp.log(mp.pi))

def crossings(x,zeros,Tmax=70.0,step=0.02):
    n,c=prime_power_terms(x); logn=np.log(n)
    Ts=np.arange(0.0,Tmax+step,step)
    vals=np.array([theta(T)/np.pi+1-(1/np.pi)*np.sum(c*np.sin(T*logn)) for T in Ts])
    rows=[]
    for k,z in enumerate(zeros,start=1):
        idx=np.where((vals[:-1]-k)*(vals[1:]-k)<0)[0]
        cand=[Ts[i]-(vals[i]-k)*(Ts[i+1]-Ts[i])/(vals[i+1]-vals[i]) for i in idx]
        if cand:
            cc=min(cand,key=lambda v:abs(v-z)); rows.append((k,z,cc,cc-z,len(cand)))
        else:
            rows.append((k,z,None,None,0))
    return rows

def main():
    start=time.time()
    emit("Seam-carry zero crossings: finite prime-power ledger predicts integer crossings")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    zeros=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,16)])
    emit("zeros="+" ".join(f"{z:.12g}" for z in zeros))
    for x in [100,1000,10000,100000]:
        rows=crossings(x,zeros)
        emit("")
        emit(f"[x={x}] raw prime-power ledger")
        errs=[]
        for k,z,c,err,ncand in rows:
            if c is None:
                emit(f"  k={k} zero={z:.12g} crossing=NONE")
            else:
                errs.append(err); emit(f"  k={k} zero={z:.12g} crossing={c:.12g} err={err:.12g} candidates={ncand}")
        emit(f"  mean_err={np.mean(errs):.12g} mean_abs_err={np.mean(np.abs(errs)):.12g} max_abs_err={np.max(np.abs(errs)):.12g} matched={len(errs)}/15")
    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: crossings tracking zeros support prime-ledger production of S(T); systematic drift falsifies naive finite-seam crossing production.")

if __name__=="__main__": main()
