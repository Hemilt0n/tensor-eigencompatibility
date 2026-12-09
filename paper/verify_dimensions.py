#!/usr/bin/env python3
"""Exact modular rank checks accompanying the dimension manuscript."""
import csv
from itertools import product, combinations
from math import comb
from pathlib import Path
import numpy as np
import sympy as sp
OUT=Path(__file__).resolve().parent/'results'; OUT.mkdir(exist_ok=True)
def dims(n,m):
    s=comb(n+m-1,m); p=comb(n+m-3,m-2); k=n*comb(n+m-2,m-1)-s; e=int(m%2==0)
    q=s-p; u=p-e; w=k-u; R=s+(m-1)*k
    assert k==(m-1)*comb(n+m-2,m)
    assert R==s+(m-1)**2*comb(n+m-2,m)
    return dict(n=n,m=m,s=s,p=p,k=k,e=e,q=q,u=u,w=w,visible=R,common_kernel=n**m-R+e,ec_dimension=R-e-1)
def comps(d,n):
    return [(d,)] if n==1 else [(a,)+b for a in range(d+1) for b in comps(d-a,n-1)]
def rank_mod(M,p):
    A=np.asarray(M,dtype=np.int64).copy()%p; r=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz): continue
        i=r+int(nz[0]); A[[r,i]]=A[[i,r]]
        A[r,j:]=(A[r,j:]*pow(int(A[r,j]),-1,p))%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[None,r,j:])%p
        r+=1
        if r==A.shape[0]: break
    return r
def diagonal_interpolation(n,m):
    r=m-2; p=next(int(p) for p in sp.primerange(101,3000) if (p-1)%r==0)
    roots=[a for a in range(1,p) if pow(a,r,p)==1]
    pts=[x for x in product([0]+roots,repeat=n) if any(x) and next(a for a in x if a)==1]
    mons=comps(m-1,n); R=[]
    for x in pts:
        vals=[int(np.prod([pow(xi,ai,p) for xi,ai in zip(x,a)],dtype=np.int64))%p for a in mons]
        for i,j in combinations(range(n),2):
            row=np.zeros(n*len(mons),dtype=np.int64)
            row[j*len(mons):(j+1)*len(mons)]=np.array(vals)*x[i]
            row[i*len(mons):(i+1)*len(mons)]=-np.array(vals)*x[j]
            R.append(row)
    rank=rank_mod(R,p); expected=n*len(mons)-comb(n+m-3,m-2)-1
    assert len(pts)==sum((m-1)**i for i in range(n)); assert rank==expected
    return dict(n=n,m=m,prime=p,points=len(pts),rank=rank,expected=expected)
def contraction_ranks(n,m):
    words=list(product(range(n),repeat=m)); a=comps(m-1,n); b=comps(m,n)
    A={z:i for i,z in enumerate(a)}; B={z:i for i,z in enumerate(b)}
    pairs=list(combinations(range(n),2)); jdim=n*len(a); wdim=len(pairs)*len(b)
    J=np.zeros((m*jdim,len(words)),dtype=np.int64); W=np.zeros((m*wdim,len(words)),dtype=np.int64)
    for c,word in enumerate(words):
        cnt=np.bincount(word,minlength=n)
        for j,i in enumerate(word):
            ex=cnt.copy(); ex[i]-=1; J[j*jdim+i*len(a)+A[tuple(ex)],c]=1
            for z,(u,v) in enumerate(pairs):
                if i not in (u,v):continue
                e=ex.copy(); e[u if i==v else v]+=1
                W[j*wdim+z*len(b)+B[tuple(e)],c]=1 if i==v else -1
    d=dims(n,m); jr=rank_mod(J,1009); wr=rank_mod(W,1009)
    assert jr==d['visible'] and wr==jr-d['e']
    # Test the tangent rank of the map to a product of projective coefficient spaces.
    # Choose a reproducible input tensor; eliminate the scale of each block.
    rng=np.random.default_rng(20261209+n*100+m)
    for attempt in range(16):
        a0=rng.integers(0,1009,size=len(words),dtype=np.int64)
        y=(W@a0)%1009
        if all(np.any(y[j*wdim:(j+1)*wdim]) for j in range(m)):
            break
    else: raise AssertionError('no nonzero block sample')
    P=W.copy()
    for j in range(m):
        block=P[j*wdim:(j+1)*wdim]; v=y[j*wdim:(j+1)*wdim]
        pivot=int(np.flatnonzero(v)[0])
        block[:]=(v[pivot]*block-v[:,None]*block[pivot,:])%1009
    pr=rank_mod(P,1009)
    assert pr==d['ec_dimension']
    return dict(n=n,m=m,prime=1009,joint_rank=jr,wedge_rank=wr,common_kernel=n**m-wr,expected_kernel=d['common_kernel'],projective_rank=pr,expected_dimension=d['ec_dimension'])
def write(name,rows):
    with (OUT/name).open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0].keys());out.writeheader();out.writerows(rows)
if __name__=='__main__':
    shapes=[(n,m) for n in (2,3,4) for m in (3,4,5)]+[(2,6),(3,6)]
    write('dimensions.csv',[dims(n,m) for n in range(2,7) for m in range(3,9)])
    interp=[diagonal_interpolation(n,m) for n,m in shapes];write('interpolation.csv',interp)
    ranks=[contraction_ranks(n,m) for n,m in shapes];write('contraction_ranks.csv',ranks)
    print(f'Passed {len(interp)} interpolation checks and {len(ranks)} triples of joint, wedge and projective ranks.')
