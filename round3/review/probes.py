"""Portable adaptation of the QA reviewer's direct sampled transform.
Writes independent expected readings, never the production probe values.
The fixture and PCG streams are shared. Uses no GPU buffers or film decoder.
"""
import os
for var in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):os.environ[var]="1"
from pathlib import Path
import json,hashlib,sys,math
import numpy as np
from scipy.fft import rfftn
from scipy.special import spherical_jn
from time import perf_counter
start=perf_counter()
root=Path(__file__).resolve().parents[1]
master=root/'proof/edition'
sys.path.insert(0,str(root/"src"))
from physics import packets
# Use identical packet parameters, separately rederive their exact sampled finite transform.
A,C,D=map(np.asarray,zip(*packets(301)))
assert A.size==96
I=np.arange(128)/128
R=np.arange(-44,45)
F=np.exp(-2j*np.pi*np.outer(R,I))/128
g=np.zeros((96,3,128))
for shift in (-1,0,1):
 g+=np.exp(-.5*((I-C[:,:,None]+shift)/D[:,:,None])**2)
coef=g@F.T
# One half of the grid through symmetry, x = 0 included only once.
x,y,z=np.ogrid[0:45,-44:45,-44:45]
rr=x*x+y*y+z*z
x,y,z=np.where((rr<=44**2)&(rr>0));y-=44;z-=44
r2=x*x+y*y+z*z
weight=1+(x>0).astype(int)
assert weight.sum()==356636 and (r2==1).dot(weight)==6
Z=np.zeros(x.shape,complex)
for i in range(len(A)):
 Z+=A[i]*coef[i,0,44+x]*coef[i,1,44+y]*coef[i,2,44+z]
raw=np.random.Generator(np.random.PCG64(707)).standard_normal((128,128,128))
noise=rfftn(raw,workers=1)[z,y,x]/(128**1.5)
del raw
Z+=.56*noise*np.exp(-(np.sqrt(r2)/40)**4)/np.sqrt(4*np.pi*r2**1.5)
P=np.bincount(r2,weight*abs(Z)**2)
print('zeta rms, conservative amplitude bound (ppm), shell count',math.sqrt(P.sum()),8*weight.dot(abs(Z)),np.count_nonzero(P))
probes=np.array([[59,68,52],[45,43,66],[76,55,54],[90,79,78],[108,46,15],[114,108,55]])
# signed trace at voxel p uses F_p[r] = sum on shell r of Re(coeff * e^(2πi k·p/128)).
U=np.exp(2j*np.pi*I)
B=np.array([np.bincount(r2,weight*(Z*U[(px*x+py*y+pz*z)%128]).real) for px,py,pz in probes])
rows=[json.loads(s) for s in (master/'steps.jsonl').read_text().splitlines() if s.endswith('}')]
j=np.array([r['j'] for r in rows])
assert np.array_equal(np.arange(len(j))*2,j)
ω=(2*np.pi)*(2*299792.458/np.sqrt(3)/960000)*np.sqrt(np.arange(len(P)))
u=np.sin(np.pi*j/3072)
def transfer(v):
 q=np.outer(v,ω)
 return 4*q*spherical_jn(1,q)
T=transfer(u)
ref=T@B.T
gpu=np.array([r["signed_probe_ppm"] for r in rows])
rms=np.array([r["rms_ppm"] for r in rows])
print('rms_max_abs_ppm',abs(np.sqrt((T**2)@P)-rms).max())
a=abs(ref)>.01
idx=np.unravel_index(abs(gpu-ref).argmax(),ref.shape)
print(len(j),gpu.size,'resolved',a.sum(),'opposite',((gpu*ref<=0)&a).sum(),'peak ppm',abs(gpu-ref).max(),'step',j[idx[0]],'voxel xyz',probes[idx[1]])
print('relative L2 (matched, flipped sign, wrong clock, next row)',*[np.linalg.norm(gpu-b)/np.linalg.norm(ref) for b in (ref,-ref,transfer(u**2)@B.T,np.vstack([ref[1:],ref[-1:]]))])

predicted=np.sqrt((T**2)@P)
assert len(rows)==769 and int(a.sum())==4600
assert abs(gpu-ref).max()<4e-5
assert not np.any((gpu*ref<=0)&a)
assert abs(predicted-rms).max()<1e-10
report=dict(xyz=probes.tolist(),units="ppm",rows=[
    dict(j=int(k),probes=row.tolist(),rms=float(value))
    for k,row,value in zip(j,ref,predicted,strict=True)])
(root/'review/probes.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
