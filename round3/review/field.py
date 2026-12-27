"""Challenge the actual saved production grids. No shader or launch routine reused.
Shared assumptions: the table of packets, PCG64 streams, sign/units, periodic domain.
Independent Gaussian transform, white-noise transform convention, radial transfer via
spherical Bessel j1, direct clock and FFT library. Partial mode is progress only.
"""
import argparse
import json
import math
import sys
import hashlib
from pathlib import Path
import numpy as np
from scipy import fft, special
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'src'))
from physics import packets

n=128
targets=[2,4,6,8,12,16,22,32,48,64,96,128,192,256,320,384,512,640,768,896,1024,1152,1280,1408,1504,1536]
freq=np.arange(n)
freq[freq>=64]-=128
r2=freq[:,None,None]**2+freq[None,:,None]**2+freq[None,None,:]**2
sel=(r2>0)&(r2<=44*44)
k=2*math.pi*np.sqrt(r2[sel])/960000.0
omega=k*299792.458*2/math.sqrt(3)


def analytic():
    z=np.zeros((n,)*3,dtype=np.complex128)
    for a,x,sigma in packets(301):
        axes=[math.sqrt(2*math.pi)*w*np.exp(-2*math.pi**2*w*w*freq**2-2j*math.pi*freq*v)
              for w,v in zip(sigma,x)]
        xx,yy,zz=axes
        z+=a*zz[:,None,None]*yy[None,:,None]*xx[None,None,:]
    data=np.random.Generator(np.random.PCG64(707)).standard_normal((n,)*3)
    # Unnormalized inverse with conjugation through sign reversal for real noise.
    noise=fft.ifftn(data).conj()*n**1.5
    r=np.sqrt(r2[sel])
    return z[sel]+noise[sel]*.56*np.exp(-(r/40)**4)/np.sqrt(4*np.pi*r**3)


def digest(a):
    return hashlib.sha256(a).hexdigest()


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('run',type=Path)
    ap.add_argument('--partial',action='store_true')
    args=ap.parse_args()
    path=args.run
    sequence=[json.loads(v) for v in (path/'steps.jsonl').read_text().splitlines()]
    assert [a['j'] for a in sequence]==list(range(0,2*len(sequence),2))
    by_j={a['j']:a for a in sequence}
    if not args.partial:
        assert list(by_j)==list(range(0,1537,2))
    assert by_j[0]['minimum']==by_j[0]['maximum']==0
    assert by_j[0]['mass_density_kg_m3'] is None
    assert len(k)==356636
    zeta=analytic()
    result={}
    result['sum_abs_zeta_ppm']=float(abs(zeta).sum())
    result['global_abs_contrast_bound_ppm']=result['sum_abs_zeta_ppm']*8
    result['directions']=len(omega)
    result['shells']=len(np.unique(r2[sel]))
    result['max_step_bound_rad']=float(max(omega)*np.pi/(2*1536))
    result['t_error_s']=max(abs(a['t']-math.sin(j*math.pi/3072)**2) for j,a in by_j.items())
    assert result['t_error_s']<1e-10
    result['global_grid_min_ppm']=min(a['minimum'] for a in by_j.values())
    result['global_grid_max_ppm']=max(a['maximum'] for a in by_j.values())
    result['min_rms_positive_ppm']=min(a['rms_ppm'] for j,a in by_j.items() if j)
    result['max_rms_ppm']=max(a['rms_ppm'] for a in by_j.values())
    slope=4/3*omega**2*zeta
    result['slope_rms_ppm_per_s']=float(np.linalg.norm(slope))
    result['curvature_rms_ppm']=float(np.linalg.norm(zeta))
    result['slope_origin_ppm_per_s']=float(slope.real.sum())
    result['slope_anchor_ppm_per_s']=float(np.sum(slope*np.exp(2j*np.pi*(
        freq[:,None,None]*52/128+freq[None,:,None]*68/128+freq[None,None,:]*59/128
    )[sel])).real)
    result['all_times_rms_bound_ppm']=float(np.sqrt(sum_shell(zeta))*8)
    result['cut_tail_rms_upper_ppm']={str(i):float(8*np.linalg.norm(zeta[r2[sel]>i*i])) for i in (16,24,32,40)}
    result['checks']=rows=[]
    a=np.zeros_like(sel,dtype=np.complex128)
    for j in targets:
        if args.partial and j not in by_j: continue
        original=np.load(path/f'field-{j:04}.npy',allow_pickle=False)
        assert digest(original)==by_j[j]['grid']
        grid=original.astype('f8')
        u=math.sin(j*math.pi/3072)
        q=omega*u
        a[sel]=4*q*special.spherical_jn(1,q)*zeta
        ref=fft.ifftn(a,norm='forward')
        leakage=float(abs(ref.imag).max())
        ref=ref.real.copy()
        mag=float(np.linalg.norm(ref))
        err=float(np.linalg.norm(grid-ref)/mag)
        wrong=float(np.linalg.norm(grid+ref)/mag)
        rms=mag/n**1.5
        confident=abs(ref)>.01
        signs=int(((grid*ref<=0)&confident).sum())
        assert err<5e-5 and wrong>1.9 and signs==0
        assert abs(rms-by_j[j]['rms_ppm'])<1e-9 and leakage<1e-10
        assert abs(grid.mean())<1e-6
        row=dict(j=j,t=u**2,rms=rms,relL2=err,abs_max_ppm=float(abs(grid-ref).max()),
                 opposite_relL2=wrong,imag_leak_ppm=leakage,mean_ppm=float(grid.mean()),
                 sign_count=int(confident.sum()),sign_errors=signs,
                 high_k_rms_fraction=float(np.linalg.norm(a[r2>32**2])/rms))
        rows.append(row)
    assert args.partial or len(rows)==26
    dest=BASE/('build/current-field.json' if args.partial else 'review/field.json')
    dest.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(len(rows),'checkpoints. Worst relative L2, max ppm, sign count and errors',
          max(t['relL2'] for t in rows),max(t['abs_max_ppm'] for t in rows),
          sum(t['sign_count'] for t in rows),sum(t['sign_errors'] for t in rows))


def sum_shell(z):
    return float(np.vdot(z,z).real)


if __name__=='__main__': main()
