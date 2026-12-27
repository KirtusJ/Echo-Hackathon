"""Expand a 26-point sample to the complete *displayed* trajectory, without a camera.
Index real grids in z,y,x order. No MP4 writes. Set OPENBLAS_NUM_THREADS=1.
"""
import json
import math
import time
import numpy as np
from field import BASE, analytic, fft, special, r2, sel, omega, targets, digest, n
from device import Fluid, Initial, context, PILOT_STEP


def main():
    evidence=BASE/'proof'
    records=list(map(json.loads,(evidence/'steps.jsonl').read_text().splitlines()))
    assert [a['j'] for a in records]==list(range(0,1537,2))
    manifest=json.loads((evidence/'run.json').read_text())
    gl=context()
    start=time.perf_counter()
    initial=Initial()
    assert digest(initial.zeta)==manifest['zeta']
    f=Fluid(gl,initial)
    ref=np.zeros((n,n,n),dtype=np.complex128)
    zeta=analytic()
    ref[sel]=zeta
    report=dict(driver=gl.info['GL_VERSION'],renderer=gl.info['GL_RENDERER'],
                film_sha=manifest['sha256'],zeta_sha=manifest['zeta'],
                max_seed_coefficient_difference_ppm=float(abs(zeta-initial.zeta[sel]).max()))
    # Low moments for the post-exposure challenge. Units ppm.
    def local(a):
        low=a[0,0,1:4]
        return dict(mode_minus1_0_1=abs(complex(a[1,0,-1])),
                    axial_modes=[[float(z.real),float(z.imag)] for z in low],
                    second_difference=abs(complex(low[0]-2*low[1]+low[2])))
    report['challenge']=dict(sampled=local(initial.zeta),analytic=local(ref))
    ids=r2[sel]
    w=2*np.pi*np.sqrt(np.arange(44*44+1))/960000*2*299792.458/np.sqrt(3)
    def reference(j):
        u=math.sin(j*math.pi/3072)
        # One multiplier per squared radius. Real transform exploits conjugacy.
        q=u*w
        ref[sel]=zeta*(4*q*special.spherical_jn(1,q))[ids]
        return fft.irfftn(ref[:,:,:65],s=(n,n,n),norm='forward',workers=1)
    def compare(j):
        field=f.read()
        assert gl.error=='GL_NO_ERROR' and np.all(np.isfinite(field))
        expected=reference(j)
        error=field-expected
        diff=float(np.linalg.norm(error)/np.linalg.norm(expected))
        confident=(np.abs(expected)>.01)
        wrong=int(np.count_nonzero(((field>0)!=(expected>0))&confident))
        row=dict(j=j,relL2=diff,max_ppm=float(np.max(abs(error))),
                 signs=int(np.count_nonzero(confident)),mismatches=wrong)
        if j in (512,1536):
            row['opposite_points']=[[float(grid[0,0,0]),float(grid[64,64,64])]
                                    for grid in [field,expected]]
        return field,row
    rows=[]
    assert digest(f.read())==records[0]['grid'] and not np.any(f.read())
    for a in records[1:]:
        j=a['j']
        f.step(emit=False)
        f.step()
        field,row=compare(j)
        assert digest(field)==a['grid'],j
        rows.append(row)
        if j%128==0: print(j,round(time.perf_counter()-start,1),flush=True)
    report['hash_matches']=len(rows)+1
    report['summary']=dict(signs=sum(a['signs'] for a in rows),
        errors=sum(a['mismatches'] for a in rows),max_rel=max(rows,key=lambda a:a['relL2']),
        max_absolute=max(rows,key=lambda a:a['max_ppm']))
    report['rows']=rows
    report['step_sensitivity']=sensitivity={}
    for name,h,substeps in [('half',PILOT_STEP/2,4),('double',PILOT_STEP*2,1)]:
        f.reset()
        sample=[]
        for j in range(2,1537,2):
            emit=j in targets
            for d in range(substeps):
                f.step(h,emit=emit and d==substeps-1)
            if emit: sample.append(compare(j)[1])
        # For double h the rotation routine may take the driver's trig path.
        sensitivity[name]=dict(max_rel=max(a['relL2'] for a in sample),
            max_absolute=max(a['max_ppm'] for a in sample),
            sign_errors=sum(a['mismatches'] for a in sample),rows=sample)
        print(name,sensitivity[name]['max_rel'],sensitivity[name]['sign_errors'],flush=True)
    (BASE/'review'/'trajectory.json').write_text(json.dumps(report,indent=1)+'\n')
    print(report['summary'],report['challenge'],flush=True)
    assert not report['summary']['errors'] and report['summary']['max_rel']['relL2']<5e-5

if __name__=='__main__': main()
