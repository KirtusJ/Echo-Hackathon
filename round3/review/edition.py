"""Compare the accepted run with the re-exposure, before video compression."""
import argparse, hashlib, json
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parents[1]


def read(d):
    rows=list(map(json.loads,(d/'steps.jsonl').read_text().splitlines()))
    info=json.loads((d/'run.json').read_text())
    with (d/'ECHO-III.mp4').open('rb') as f:
        assert info['sha256']==hashlib.file_digest(f,'sha256').hexdigest()
    thumb=np.fromfile(d/'video.rgb',dtype='u1').reshape(769,108,192,3)
    return rows,info,thumb


def check(base,edition):
    old,ref,a=read(base)
    new,run,b=read(edition)
    assert run['base_sha256']==ref['sha256']
    assert run['edition']=='vermilion' and run['grid_matches']==769
    assert run['hashes']==ref['hashes'] and run['zeta']==ref['zeta']
    assert [r['j'] for r in old]==list(range(0,1537,2))
    for x,y in zip(old,new,strict=True):
        assert x.pop('rgba')!=y.pop('rgba')
        assert x==y
    # The header is 308 px high. The first unaffected 20x20 block begins at 320.
    assert np.all((a[:,:16]!=b[:,:16]).any(axis=(1,2,3)))
    assert np.array_equal(a[1:,16:],b[1:,16:])
    result=dict(accepted=ref['sha256'],vermilion=run['sha256'],
                records_equal_except_rgba=len(new),changed_headers=len(b),
                matched_positive_thumbnails=len(b)-1,
                check='all RGB bytes from row 16 at 192x108, before encoding, except the boundary',
                matched_bytes=b[1:,16:].size,
                sha256=hashlib.sha256(b[1:,16:].tobytes()).hexdigest())
    print(result)
    (ROOT/'review/edition.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('base',type=Path)
    parser.add_argument('edition',type=Path)
    ns=parser.parse_args()
    check(ns.base,ns.edition)
