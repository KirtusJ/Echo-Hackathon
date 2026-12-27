"""Pin chosen FP32 inputs and signed field observations as exact rational numbers.
This does not verify a floating-point transform. It checks its transcription.
"""
import argparse
import json
import hashlib
from pathlib import Path
import sys
import numpy as np
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'src'))
from physics import Initial


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rational(x,divisor=1):
    a,b=float(x).as_integer_ratio()
    return f"({a} / {b*divisor})"


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--run',type=Path,help='Also compare to archived raw GPU grids')
    ap.add_argument('--write',action='store_true',help='Refresh declarations and receipt')
    args=ap.parse_args()
    a=Initial()
    metadata=json.loads((BASE/'proof/run.json').read_text())
    assert digest(a.zeta)==metadata['zeta']
    z=a.zeta.astype('c8')
    neg=(-np.arange(a.n))%a.n
    partner=z[np.ix_(neg,neg,neg)].conj()
    delta=np.abs(z.astype('c16')-partner)
    bad=np.argwhere(delta!=0)
    # We observed one mismatched conjugate pair. Real synthesis equals that
    # after Hermitian projection in exact arithmetic (First.Local.real_readout).
    sym=(z.astype('c16')+partner)*.5
    assert np.array_equal(sym,sym[np.ix_(neg,neg,neg)].conj())
    modes=np.stack(np.where(a.mask),axis=-1)[:,::-1].astype('i8')
    modes[modes>=64]-=128
    code=modes@np.array([1,89,7921],dtype='i8')
    assert len(set(code))==len(modes)==356636
    assert np.max(abs(modes))==44
    assert not np.any(np.all(modes==0,axis=1))
    evidence=dict(zeta_c8=digest(z),count=len(modes),code_max=int(max(abs(code))),
                  hermitian=bool(len(bad)==0),mismatch_zyx=bad.tolist(),
                  residual_max_ppm=float(delta.max()),residual_l1_ppm=float(delta.sum()),
                  projected_c16=digest(sym),readings={})
    decl=[]
    for name,xyz in [('a',(1,0,0)),('b',(2,0,0)),('c',(3,0,0)),('g',(-1,0,1))]:
        t=z[xyz[::-1]]
        assert complex(t)==sym[xyz[::-1]]
        re,im=rational(t.real,10**6),rational(t.imag,10**6)
        decl.append(f"def {name} : ℂ := ⟨{re}, {im}⟩")
        evidence['readings'][name]=dict(xyz=xyz,ppm=[float(t.real),float(t.imag)],fraction=[re,im])
    trajectory=json.loads((BASE/'review/trajectory.json').read_text())
    frames=list(map(json.loads,(BASE/'proof/steps.jsonl').read_text().splitlines()))
    for j,names in [(512,'uv'),(1536,'pq')]:
        row=trajectory['rows'][j//2-1]
        assert row['j']==j and frames[j//2]['j']==j
        for index,(name,x) in enumerate(zip(names,row['opposite_points'][0],strict=True)):
            loc=(64*index,)*3
            if args.run:
                d=np.load(args.run/f'field-{j:04}.npy',allow_pickle=False)
                assert digest(d)==frames[j//2]['grid'] and float(d[loc])==x
            assert float(np.float32(x))==x
            decl.append(f"def {name} : ℝ := {rational(x)}")
            evidence['readings'][name]=dict(xyz=loc,step=j,ppm=x,exact_ppm=rational(x))
    lines='\n'.join(decl)
    output=BASE/'proof/readings.json'
    if args.write:
        (BASE/'build/constants.txt').write_text(lines+'\n',encoding='utf-8')
        output.write_text(json.dumps(evidence,indent=2)+'\n')
        print(lines)
    else:
        assert json.loads(output.read_text())==json.loads(json.dumps(evidence))
        lean=(BASE/'First/Readings.lean').read_text(encoding='utf-8')
        assert lines in lean
        print('Eight readings transcribed. Projected symmetry checked, signed labels',len(modes),
              'max code',evidence['code_max'],'raw grids checked',bool(args.run))


if __name__=='__main__': main()
