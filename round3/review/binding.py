"""Single-solver regression after Issue 17. Compare the complete displayed trajectory.

Uses the patched device by default. Does not re-encode the original movie.
"""
from pathlib import Path
import sys
import numpy as np
import json
import hashlib

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from film import context, Fluid, Initial, module_hashes, fingerprint

if not __debug__:
    raise RuntimeError('Run checks with assertions enabled')


def main():
    master=json.loads((ROOT/'proof/run.json').read_text())
    old=master['hashes']
    after=module_hashes()
    assert sorted(k for k in old if old[k]!=after[k])==['device.py','typeplate.py']
    original=(ROOT/'proof/baseline/device.py').read_bytes().replace(b'\r\n',b'\n')
    assert fingerprint(original)==old['device.py']
    c=context()
    f=Fluid(c,Initial())
    assert fingerprint(f.initial.zeta)==master['zeta']
    records=list(map(json.loads,(ROOT/'proof/steps.jsonl').read_text().splitlines()))
    assert [a['j'] for a in records]==list(range(0,1537,2))
    h=hashlib.sha256()
    rms=[]
    for row in records:
        j=row['j']
        if j:
            f.step(emit=False)
            f.step()
        grid=f.read()
        assert c.error=='GL_NO_ERROR' and fingerprint(grid)==row['grid'],j
        assert all(row[k]==v for k,v in f.pilot.measures().items())
        measured=float(np.std(grid,dtype='f8'))
        predicted=row['rms_ppm']
        if j:
            rel=abs(measured/predicted-1)
            assert rel<5e-5
            rms.append(dict(j=j,measured_std_ppm=measured,expected_rms_ppm=predicted,relative=rel))
        h.update(bytes.fromhex(row['grid']))
        if j%256==0: print('match',j,flush=True)
    assert module_hashes()==after
    result=dict(issue=17,old_sha256=old['device.py'],patched_sha256=after['device.py'],
                base_film=master['sha256'],render=c.info['GL_RENDERER'],version=c.info['GL_VERSION'],
                matches=len(records),sha256_of_concatenated_binary_grid_digests=h.hexdigest())
    result.update(worst_std_vs_rms=max(x['relative'] for x in rms),
                  patched_sources=after)
    print('Worst measured std deviation vs spectral RMS',result['worst_std_vs_rms'])
    result['readings']=rms
    (ROOT/'review/binding.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
