"""Reconstruct the historical one-solver renderer in build/archive.
Only the old device and type control is taken from proof/baseline. No working files changed.
"""
from pathlib import Path
import json
from hashlib import sha256
import shutil

ROOT=Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError('Run checks with assertions enabled')


def main():
    dest=ROOT/'build/archive/src'
    dest.mkdir(exist_ok=True,parents=True)
    run=json.loads((ROOT/'proof/edition/run.json').read_text())
    files=dict(run['hashes'])
    files['edition.py']=run['edition_sources']['src/edition.py']
    for name,digest in files.items():
        assert Path(name).name==name
        p=ROOT/('proof/baseline' if name in ('device.py','typeplate.py') else 'src')/name
        assert sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()==digest,name
        shutil.copyfile(p,dest/name)
    cards=dest.parent/'build'
    cards.mkdir(exist_ok=True)
    for i,digest in enumerate(run['typeset'],1):
        p=ROOT/f'build/card-{i}.png'
        assert sha256(p.read_bytes()).hexdigest()==digest,p
        shutil.copyfile(p,cards/p.name)
    # typeplate.py uses ROOT.parent/art/fonts, relative to this historical tree.
    fonts=dest.parents[1]/'art/fonts'
    fonts.mkdir(exist_ok=True,parents=True)
    for p in (ROOT.parent/'art/fonts').glob('*.ttf'):
        shutil.copyfile(p,fonts/p.name)
    print('Historical edition staged. Single solver only.')


if __name__=='__main__':
    main()
