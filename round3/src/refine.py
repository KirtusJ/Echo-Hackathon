"""Refine the early optical integral on the SAME grid trajectory.
Render a lossless prefix on scratch space. Supply the chosen cut after the
first encode closes. Each logged density hash must agree before any replacement.
"""
import argparse
import json
import os
from pathlib import Path
import time
import numpy as np
from PIL import Image
from film import (W,H,STRIDE,PICKS,Fluid,Initial,View,Plate,context,
                  field_record,fingerprint,module_hashes)

def refine(run,path,stop,count):
    path.mkdir(exist_ok=True,parents=True)
    source=json.loads((run/'run.json').read_text())
    assert source['hashes']==module_hashes()
    rows=list(map(json.loads,(run/'steps.jsonl').read_text().splitlines()))
    assert stop%STRIDE==0 and rows[-1]['j']>=stop
    start=time.perf_counter()
    f=Fluid(context(),Initial())
    v=View(f,W,H,count)
    p=Plate(W,H)
    assert source['zeta']==fingerprint(f.initial.zeta)
    print(f.c.info['GL_RENDERER'],count,'samples per ray',flush=True)
    for j in range(1,stop+1):
        show=j%STRIDE==0
        f.step(emit=show)
        if not show: continue
        row=rows[j//STRIDE]
        assert row['j']==j and row['grid']==fingerprint(f.read())
        assert f.pilot.t==row['t'] and f.pilot.u==row['u']
        out=path/f'step-{j:04d}'
        receipt=out.with_suffix('.json')
        if receipt.exists():
            old=json.loads(receipt.read_text())
            assert old['j']==j and old['samples']==count and old['grid']==row['grid']
            continue
        buf=v.draw(p)
        assert f.c.error=='GL_NO_ERROR'
        out.with_suffix('.rgba').write_bytes(buf)
        im=Image.frombytes('RGBA',(W,H),buf)
        out.with_suffix('.rgb').write_bytes(im.reduce(20).convert('RGB').tobytes())
        if j in PICKS:
            im.convert('RGB').save(out.with_suffix('.jpg'),quality=97,subsampling=0)
        receipt.write_text(json.dumps(dict(j=j,grid=row['grid'],samples=count,
                                          rgba=fingerprint(buf),t=f.pilot.t))+'\n')
        if j%12==0 or j<=6 or j==stop:
            print('verified grid',j,'through',stop,'elapsed',round(time.perf_counter()-start,1),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('run',type=Path)
    ap.add_argument('path',type=Path)
    ap.add_argument('stop',type=int)
    ap.add_argument('--samples',type=int,default=320)
    a=ap.parse_args()
    refine(a.run,a.path,a.stop,a.samples)
