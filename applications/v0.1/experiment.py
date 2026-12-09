"""Reproducible compatibility-constrained field learning (real coefficients)."""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[key]='1'
import csv, math, itertools
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, block_diag, eigh, solve
from sklearn.datasets import load_digits
OUT=Path(__file__).resolve().parent/'results'
OUT.mkdir(exist_ok=True)

def exponents(n,d):
    return [a for a in itertools.product(range(d+1),repeat=n) if sum(a)==d]
def mult(a):
    return math.factorial(sum(a))/math.prod(math.factorial(i) for i in a)
def basis(n,m):
    beta=np.array(exponents(n,m-1)); alpha=exponents(n,m)
    b=len(beta); q=n*b; U=np.zeros((q,len(alpha))); lookup={tuple(x):i for i,x in enumerate(beta)}
    for j,a in enumerate(alpha):
        for i in range(n):
            if a[i]:
                v=list(a);v[i]-=1;U[i*b+lookup[tuple(v)],j]=math.sqrt(a[i]/m)
    W=null_space(U.T); c=np.ones((m,1))/np.sqrt(m); Z=null_space(c.T)
    H=np.column_stack((np.kron(c,U),np.kron(Z,W)))
    R=np.column_stack((np.kron(c,U),np.kron(np.eye(m),W)))
    S=np.kron(c,U)
    assert np.linalg.norm(H.T@H-np.eye(H.shape[1]))<1e-10
    return beta,U,W,H,R,S

def phi(x,beta):
    return np.prod(x[:,None,:]**beta[None,:,:],axis=2)*np.sqrt([mult(a) for a in beta])
def sphere(rng,N,n):
    x=rng.normal(size=(N,n));return x/np.linalg.norm(x,axis=1,keepdims=True)
def predict(P,t,m,n):
    return np.einsum('sb,jib->jsi',P,t.reshape(m,n,-1))
def tensor_fields(A,beta):
    m=A.ndim;n=A.shape[0]; b=len(beta); lookup={tuple(x):i for i,x in enumerate(beta)}
    out=np.zeros((m,n,b))
    for idx in itertools.product(range(n),repeat=m-1):
        z=tuple(np.bincount(idx,minlength=n)); j=lookup[z]
        for role in range(m):out[role,:,j]+=np.moveaxis(A,role,0)[(slice(None),)+idx]/math.sqrt(mult(z))
    return out.ravel()

def eigfit(G,b):
    d,V=eigh((G+G.T)/2); d=np.maximum(d,0); p=V.T@b
    return lambda l: V@(p/(d+l))
LAM=np.logspace(-7,0,8)
def fourier_columns(m):
    j=np.arange(m); cols=[]; sizes=[]
    for k in range(1,m//2+1):
        if 2*k==m:
            cols.append((-1.)**j/np.sqrt(m));sizes.append(1)
        else:
            cols.extend([np.sqrt(2/m)*np.cos(2*np.pi*k*j/m),np.sqrt(2/m)*np.sin(2*np.pi*k*j/m)]);sizes.append(2)
    return np.column_stack(cols),sizes

def fit_models(train,val,B,noise,band=False):
    beta,U,W,H,R,S=B; m=len(train); n=U.shape[0]//len(beta); q=U.shape[0]; I=np.eye(m*q); P=H@H.T
    counts=sum(len(x) for x,y in train); weights=1/np.asarray(noise)**2;weights/=weights.mean()
    G=block_diag(*[np.kron(np.eye(n),weights[j]*(x.T@x)/counts) for j,(x,y) in enumerate(train)])
    rhs=np.concatenate([(weights[j]*y.T@x/counts).ravel() for j,(x,y) in enumerate(train)])
    def score(t):
        z=t.reshape(m,n,-1)
        return sum(np.sum((x@z[j].T-y)**2) for j,(x,y) in enumerate(val))/sum(y.size for x,y in val)
    models={}
    for name,A in [('independent',I),('radial',R),('hard',H),('gradient',S)]:
        f=eigfit(A.T@G@A,A.T@rhs);cand=[A@f(l) for l in LAM]; models[name]=min(cand,key=score)
        if name=='independent':
            models['postproject']=min([P@t for t in cand],key=score)
            per=[]
            for j,(x,y) in enumerate(val):
                block=[t.reshape(m,n,-1)[j] for t in cand]
                per.append(min(block,key=lambda z:np.sum((x@z.T-y)**2)))
            models['independent_role']=np.array(per).ravel()
            # One missing role: predict by observed mean, or exact plug-in completion.
            present=[j for j,(x,y) in enumerate(train) if len(x)]
            if len(present)==m-1:
                absent=next(j for j in range(m) if j not in present)
                def fill(t,complete):
                    v=t.reshape(m,q).copy();mu=v[present].mean(0)
                    v[absent]=m*U@(U.T@mu)-v[present].sum(0) if complete else mu
                    return v.ravel()
                models['meanfill']=fill(models[name],False);models['plugin']=fill(models[name],True)
    cand=[]
    for tau in (0,.001,.01,.1,1):
        f=eigfit(G+tau*(I-P),rhs);cand.extend(f(l) for l in LAM)
    models['soft']=min(cand,key=score)
    # Frequency-aware ridge: the common form and role differences have distinct penalties.
    GH=H.T@G@H; bh=H.T@rhs; d0=U.shape[1]; d1=H.shape[1]-d0
    cand=[]
    for l0 in (1e-6,1e-4,1e-2,1):
        for l1 in (1e-6,1e-4,1e-2,1):
            cand.append(H@solve(GH+np.diag(np.repeat([l0,l1],[d0,d1])),bh,assume_a='pos'))
    models['split']=min(cand+[models['hard']],key=score)
    models['adaptive']=min([models[k] for k in ('soft','gradient','split','radial','independent_role')],key=score)
    if band:
        Z,sizes=fourier_columns(m); perm=np.array([0,2,5,1,4,3]); assert m==6
        dims=[U.shape[1]]+[a*W.shape[1] for a in sizes]
        for name,Z0 in [('fourier',Z),('scrambled',Z[perm])]:
            A=np.column_stack((S,np.kron(Z0,W)));gg=A.T@G@A;bb=A.T@rhs
            assert np.linalg.norm(A@A.T-P)<1e-9
            cand=[models['split']]
            for ls in itertools.product((1e-4,1e-2,1),repeat=len(dims)):
                cand.append(A@solve(gg+np.diag(np.repeat(ls,dims)),bb,assume_a='pos'))
            models[name]=min(cand,key=score)
    return models

def evaluate(rows,setting,seed,models,truth,test,m,n,missing=-1):
    actual=predict(test,truth,m,n);den=np.sum(actual**2);cden=np.sum(truth**2);dc=np.sum((actual-actual.mean(0))**2)
    for name,t in models.items():
        err=predict(test,t,m,n)-actual
        rows.append(dict(setting=setting,seed=seed,method=name,pred_nmse=np.sum(err**2)/den,coef_nmse=np.sum((t-truth)**2)/cden,missing_nmse=(np.sum(err[missing]**2)/np.sum(actual[missing]**2) if missing>=0 else np.nan),contrast_nmse=np.sum((err-err.mean(0))**2)/dc,contrast_fraction=dc/den))

def synthetic(rows):
    n=4;m=3;B=basis(n,m);beta,U,W,H,R,S=B;P=H@H.T;q=U.shape[0]
    for seed in range(20):
        rng=np.random.default_rng(1000+seed);test=phi(sphere(rng,300,n),beta)
        t=H@rng.normal(size=H.shape[1]);t/=np.sqrt(np.mean(predict(test,t,m,n)**2))
        for name,counts,noise,mis in [('small',[10]*3,[.3]*3,0),('medium',[25]*3,[.3]*3,0),('large',[100]*3,[.3]*3,0),('hetero',[35,12,10],[.15,.45,.8],0),('missing',[25,25,0],[.3]*3,0),('mismatch',[25]*3,[.3]*3,.8)]:
            u=(np.eye(m*q)-P)@rng.normal(size=m*q);u*=mis*np.linalg.norm(t)/np.linalg.norm(u);truth=t+u
            def obs(N,j):
                x=phi(sphere(rng,N,n),beta);y=predict(x,truth,m,n)[j]+noise[j]*rng.normal(size=(N,n));return x,y
            train=[obs(N,j) for j,N in enumerate(counts)];val=[obs(60 if N else 0,j) for j,N in enumerate(counts)]
            models=fit_models(train,val,B,noise);evaluate(rows,name,seed,models,truth,test,m,n,2 if not counts[2] else -1)

def checks():
    n=4;m=3;beta,U,W,H,R,S=basis(n,m);q=U.shape[0];P=H@H.T;rng=np.random.default_rng(123)
    y=rng.normal(size=(20000,m*q));err=y@P
    r=[dict(check='projection_risk',expected=H.shape[1]/(m*q),actual=np.sum(err**2)/np.sum(y**2))]
    for k in range(1,m+1):
        rank=np.linalg.matrix_rank(H[:k*q]);expected=U.shape[1]+min(k,m-1)*W.shape[1];assert rank==expected
        r.append(dict(check='observed_modes_'+str(k),expected=expected,actual=rank))
    # Unequal coefficient noise: compare ordinary projection with GLS.
    sigma=np.repeat([.2,.6,1.2],q);y=rng.normal(size=(20000,m*q))*sigma
    G=H.T@(H/sigma[:,None]**2);L=H@np.linalg.solve(G,H.T/sigma[None,:]**2)
    for name,A in [('ordinary',P),('weighted',L)]:
        r.append(dict(check=name+'_risk',expected=np.sum((A*sigma[None,:])**2),actual=np.mean(np.sum((y@A.T)**2,axis=1))))
    # Missing-role tangential allocation; compare equal and optimal replication.
    Wdim=W.shape[1]; tau=np.array([.2,.8]); raw=rng.normal(size=(20000,2,Wdim))
    for name,alloc in [('equal',[20,20]),('optimal',[8,32])]:
        var=tau**2/np.array(alloc); z=(raw*np.sqrt(var)[None,:,None]).sum(1)
        r.append(dict(check='missing_allocation_'+name,expected=Wdim*sum(var),actual=np.mean(np.sum(z*z,axis=1))))
    return r

def higher_order(rows):
    for n,m in [(4,4),(3,6)]:
        B=basis(n,m);beta,U,W,H,R,S=B
        for seed in range(10):
            rng=np.random.default_rng(3000+seed+100*m);test=phi(sphere(rng,300,n),beta)
            truth=H@rng.normal(size=H.shape[1]);truth/=np.sqrt(np.mean(predict(test,truth,m,n)**2))
            for label,counts in [('all',[18]*m),('missing',[18]*(m-1)+[0])]:
                def obs(N,j):
                    x=phi(sphere(rng,N,n),beta);y=predict(x,truth,m,n)[j]+.3*rng.normal(size=(N,n));return x,y
                train=[obs(N,j) for j,N in enumerate(counts)];val=[obs(60 if N else 0,j) for j,N in enumerate(counts)]
                models=fit_models(train,val,B,[.3]*m)
                evaluate(rows,f'm{m}_n{n}_{label}',seed,models,truth,test,m,n,m-1 if label=='missing' else -1)

def digits(rows):
    n=4;m=3;B=basis(n,m);beta,U,W,H,R,S=B;P=H@H.T
    data=load_digits().images;pix=np.digitize(data,[1,6,11]);fields=[]
    for img in pix:
        # L-shaped triples: anchor, right neighbor, lower neighbor.
        a=np.zeros((n,n,n)); np.add.at(a,(img[:-1,:-1].ravel(),img[:-1,1:].ravel(),img[1:,:-1].ravel()),1/49)
        fields.append(tensor_fields(a,beta))
    fields=np.array(fields);assert np.max(np.linalg.norm(fields-fields@P,axis=1))<1e-10
    for seed in range(20):
        rng=np.random.default_rng(2000+seed);idx=rng.permutation(len(fields));testids=idx[:500];valids=idx[500:800];pool=idx[800:];truth=fields[testids].mean(0)
        test=phi(sphere(rng,300,n),beta)
        for label,counts in [('image_small',[12]*3),('image_medium',[40]*3),('image_missing',[40,40,0])]:
            used=[]
            def obs(ids,j):
                x=phi(sphere(rng,len(ids),n),beta); y=np.einsum('sb,sib->si',x,fields[ids].reshape(len(ids),m,n,len(beta))[:,j]);return x,y
            chosen=rng.choice(pool,sum(counts),replace=False);off=0;train=[];val=[]
            for j,N in enumerate(counts):
                ids=chosen[off:off+N];off+=N;train.append(obs(ids,j));val.append(obs(valids[100*j:100*j+100] if N else valids[:0],j))
            models=fit_models(train,val,B,[1]*m)
            # Full access baseline sees complete image triples, not just the probes.
            models['full_image_oracle']=fields[chosen].mean(0)
            evaluate(rows,label,seed,models,truth,test,m,n,2 if not counts[2] else -1)

def band_experiments(rows):
    n=3;m=6;B=basis(n,m);beta,U,W,H,R,S=B;Z,sizes=fourier_columns(m)
    perm=np.array([0,2,5,1,4,3]); dim=U.shape[1];k=W.shape[1]
    for seed in range(12):
        rng=np.random.default_rng(6000+seed);test=phi(sphere(rng,300,n),beta)
        # Same harmonic coefficients, either canonical or permuted role order.
        scales=np.repeat([1,1,.04,.04],[dim,2*k,2*k,k]);coef=rng.normal(size=len(scales))*scales
        for label,Z0 in [('band_ordered',Z),('band_permuted',Z[perm])]:
            A=np.column_stack((S,np.kron(Z0,W)));truth=A@coef;truth/=np.sqrt(np.mean(predict(test,truth,m,n)**2))
            def obs(N,j):
                x=phi(sphere(rng,N,n),beta);y=predict(x,truth,m,n)[j]+.3*rng.normal(size=(N,n));return x,y
            train=[obs(16,j) for j in range(m)];val=[obs(80,j) for j in range(m)]
            evaluate(rows,label,seed,fit_models(train,val,B,[.3]*m,band=True),truth,test,m,n)

def digits6(rows):
    # High-order image data: six ordered adjacent horizontal pixel roles.
    from scipy.sparse import coo_matrix
    n=3;m=6;B=basis(n,m);beta,U,W,H,R,S=B;b=len(beta);q=n*b;lookup={tuple(x):i for i,x in enumerate(beta)}
    rr=[];cc=[];vv=[]
    for col,a in enumerate(itertools.product(range(n),repeat=m)):
        for j in range(m):
            v=tuple(np.bincount(a[:j]+a[j+1:],minlength=n));rr.append(j*q+a[j]*b+lookup[v]);cc.append(col);vv.append(1/np.sqrt(mult(v)))
    C=coo_matrix((vv,(rr,cc)),shape=(m*q,n**m)).tocsr()
    pix=np.digitize(load_digits().images,[1,8]);counts=np.zeros((len(pix),n**m))
    for i,img in enumerate(pix):
        ids=sum(img[:,j:j+3]*n**(m-1-j) for j in range(m));np.add.at(counts[i],ids.ravel(),1/24)
    fields=(C@counts.T).T;assert np.max(np.linalg.norm(fields-fields@H@H.T,axis=1))<1e-10
    for seed in range(12):
        rng=np.random.default_rng(8000+seed);idx=rng.permutation(len(fields));truth=fields[idx[:500]].mean(0);test=phi(sphere(rng,300,n),beta)
        chosen=idx[800:800+18*m]
        def obs(ids,j):
            x=phi(sphere(rng,len(ids),n),beta);y=np.einsum('sb,sib->si',x,fields[ids].reshape(len(ids),m,n,b)[:,j]);return x,y
        train=[obs(chosen[j*18:(j+1)*18],j) for j in range(m)];val=[obs(idx[500+j*50:550+j*50],j) for j in range(m)]
        models=fit_models(train,val,B,[1]*m,band=True);models['full_image_oracle']=fields[chosen].mean(0)
        evaluate(rows,'image_six',seed,models,truth,test,m,n)

def save(name,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def main():
    rows=[];synthetic(rows);digits(rows);higher_order(rows);band_experiments(rows);digits6(rows);save('trials.csv',rows);save('checks.csv',checks())
    summary=[]
    for setting in dict.fromkeys(r['setting'] for r in rows):
        for method in dict.fromkeys(r['method'] for r in rows if r['setting']==setting):
            x=[r for r in rows if r['setting']==setting and r['method']==method]; d=dict(setting=setting,method=method,n=len(x))
            for key in ('pred_nmse','coef_nmse','missing_nmse','contrast_nmse','contrast_fraction'):
                a=np.array([r[key] for r in x]);d[key+'_mean']=np.mean(a);d[key+'_median']=np.median(a);d[key+'_se']=np.std(a,ddof=1)/np.sqrt(len(a))
            summary.append(d)
    save('summary.csv',summary)
    paired=[]
    from scipy.stats import t as student
    for setting in dict.fromkeys(r['setting'] for r in rows):
        group=[r for r in rows if r['setting']==setting]
        for a,b,key in [('hard','independent_role','pred_nmse'),('hard','postproject','pred_nmse'),('split','hard','pred_nmse'),('adaptive','hard','pred_nmse'),('hard','plugin','missing_nmse'),('hard','meanfill','missing_nmse'),('split','gradient','pred_nmse'),('fourier','split','pred_nmse'),('fourier','scrambled','pred_nmse'),('fourier','scrambled','contrast_nmse'),('split','gradient','contrast_nmse')]:
            aa={r['seed']:r[key] for r in group if r['method']==a};bb={r['seed']:r[key] for r in group if r['method']==b}
            d=np.array([aa[j]-bb[j] for j in sorted(aa.keys()&bb.keys())]);d=d[np.isfinite(d)]
            if len(d)>1:
                h=student.ppf(.975,len(d)-1)*np.std(d,ddof=1)/np.sqrt(len(d));paired.append(dict(setting=setting,method=a,baseline=b,metric=key,n=len(d),difference=np.mean(d),ci_low=np.mean(d)-h,ci_high=np.mean(d)+h,wins=int(sum(d<0))))
    save('paired.csv',paired)
    for setting in dict.fromkeys(r['setting'] for r in summary):
        print(setting,' '.join(f"{r['method']}:{r['pred_nmse_mean']:.4g}" for r in summary if r['setting']==setting))
if __name__=='__main__':main()
