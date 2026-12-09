#!/usr/bin/env python3
"""Exact modular ranks and rational boundary checks (not a proof of priority)."""
import csv
from itertools import product, combinations
from math import comb
from pathlib import Path
from random import Random
import numpy as np
import sympy as sp
OUT=Path(__file__).resolve().parents[1]/'results'; OUT.mkdir(exist_ok=True)
def dims(n,m):
    s=comb(n+m-1,m); p=comb(n+m-3,m-2); k=n*comb(n+m-2,m-1)-s; e=int(m%2==0)
    q=s-p; u=p-e; w=k-u; R=s+(m-1)*k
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
    return dict(n=n,m=m,prime=1009,joint_rank=jr,wedge_rank=wr,common_kernel=n**m-wr,expected_kernel=d['common_kernel'])
def matrix_M(ws,bs):
    m=len(ws); q=ws[0].rows; w=bs[0].rows; M=sp.zeros((m-1)*q+w,m)
    for j in range(1,m):
        M[(j-1)*q:j*q,0]=-ws[0]; M[(j-1)*q:j*q,j]=ws[j]
    if w:
        for j in range(m): M[(m-1)*q:,j]=bs[j]
    return M
def col(a):return sp.Matrix(len(a),1,a)
def zero(x):return all(a==0 for a in x)
def test_boundary(n,m,r,rng):
    d=dims(n,m); q,w,u=d['q'],d['w'],d['u']; base=col([1]+[rng.randrange(-3,4) for _ in range(q-1)])
    Z=list(range(r)); a=[0 if j in Z else rng.choice([-2,-1,1,2]) for j in range(m)]
    bs=[col([rng.randrange(-2,3) for _ in range(w)]) for j in range(m)]; ws=[t*base for t in a]
    if r==0:
        if rng.randrange(2)==0: bs[-1]=-a[-1]*sum((bs[j]/a[j] for j in range(m-1)),sp.zeros(w,1))
        want=zero(sum((bs[j]/a[j] for j in range(m)),sp.zeros(w,1)))
    else:
        if rng.randrange(2)==0: bs[Z[0]]=-sum((bs[j] for j in Z[1:]),sp.zeros(w,1))
        want=sp.Matrix.hstack(*(bs[j] for j in Z)).rank()<r
    actual=sp.Matrix.hstack(*ws).rank()<=1 and matrix_M(ws,bs).rank()<m; assert actual==want
    checks=0
    if r and want:
        ker=sp.Matrix.hstack(*(bs[j] for j in Z)).nullspace()[0]; support=next(j for j in Z if ker[j]!=0)
        for t in [sp.Rational(1,10),sp.Rational(1,100),sp.Rational(1,1000)]:
            c=[(ker[j] if ker[j]!=0 else t) if j in Z else t**2/a[j] for j in range(m)]
            at=[t**2/cj for cj in c]; bt=[b.copy() for b in bs]
            bt[support]=-sum((c[j]*bt[j] for j in range(m) if j!=support),sp.zeros(w,1))/c[support]
            assert all(aj!=0 for aj in at); assert zero(sum((c[j]*bt[j] for j in range(m)),sp.zeros(w,1)))
            assert matrix_M([aj*base for aj in at],bt).rank()<m; checks+=1
    assert u>0 # use a free U coordinate to keep every projective block nonzero
    return dict(n=n,m=m,zeros=r,accepted=int(actual),curve_checks=checks)
def write(name,rows):
    with (OUT/name).open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0].keys());out.writeheader();out.writerows(rows)
if __name__=='__main__':
    shapes=[(n,m) for n in (2,3,4) for m in (3,4,5)]+[(2,6),(3,6)]
    write('dimensions.csv',[dims(n,m) for n in range(2,7) for m in range(3,9)])
    interp=[diagonal_interpolation(n,m) for n,m in shapes];write('interpolation.csv',interp)
    ranks=[contraction_ranks(n,m) for n,m in shapes];write('contraction_ranks.csv',ranks)
    rng=Random(20261209)
    boundary=[test_boundary(n,m,r,rng) for n,m in [(2,3),(2,4),(2,5),(3,3),(3,4),(4,3)] for r in range(m+1) for _ in range(5)]
    write('boundary.csv',boundary)
    # Maximal minors alone have an extraneous component: a zero block
    # can provide a kernel vector even when two nonzero Q-blocks disagree.
    ws=[col([1,0]),col([0,1]),col([0,0])]; bs=[col([0]) for _ in ws]
    assert matrix_M(ws,bs).rank()<3 and sp.Matrix.hstack(*ws).rank()==2
    write('rank_counterexample.csv',[dict(m=3,rank_N=2,rank_M=matrix_M(ws,bs).rank(),compatible=0)])
    print(f'Passed {len(interp)} modular interpolation ranks, {len(ranks)} pairs of contraction ranks, {len(boundary)} exact boundary decisions, {sum(x["curve_checks"] for x in boundary)} rational curve checks.')
