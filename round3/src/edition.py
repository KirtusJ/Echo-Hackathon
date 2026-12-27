"""The vermilion release. Re-expose the exact accepted grid schedule with a new
boundary card and header. The simulation is replayed directly on the GPU.
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path
from PIL import Image
from film import (W,H,STRIDE,FPS,OPEN,HOLD,STEPS,BASE,Plate,Initial,Fluid,View,context,
                  encoder,field_record,fingerprint,module_hashes)
ROOT=BASE.parent


class Edition(Plate):
    def opening(self):
        return Image.open(ROOT/'build/card-1.png').convert('RGBA')

    def heading(self):
        return Image.open(ROOT/'build/card-2.png').convert('RGBA')


def run(run_dir,proof):
    prior=json.loads((proof/'run.json').read_text())
    rows=list(map(json.loads,(proof/'steps.jsonl').read_text().splitlines()))
    assert [x['j'] for x in rows]==list(range(0,1537,2))
    assert prior['hashes']==module_hashes()
    run_dir.mkdir(exist_ok=True,parents=True)
    video=run_dir/'ECHO-III.mp4'
    if video.exists(): raise FileExistsError(video)
    c=context()
    f=Fluid(c,Initial())
    assert fingerprint(f.initial.zeta)==prior['zeta']
    camera=View(f,W,H,160)
    plate=Edition(W,H)
    assert plate.header.size==(W,308)
    card=plate.opening()
    assert card.size==(W,H)
    print(c.info['GL_RENDERER'],c.info['GL_VERSION'],'Vermilion',flush=True)
    partial=run_dir/'ECHO-III.partial.mp4'
    cmd=encoder(partial,W,H,'qsv')
    keys=['version','renderer','vendor','python','numpy','hashes','side','cut','frequency_count',
          'zeta','h','steps','width','height','samples','rate','stride','open','hold','benchmark']
    report={k:prior[k] for k in keys}
    assert report['renderer']==c.info['GL_RENDERER'] and report['version']==c.info['GL_VERSION']
    report.update(base_sha256=prior['sha256'],encoder=cmd[1:-1],edition='vermilion',
                  counts={'2..144':320,'146..1536':160},
                  typeset=[fingerprint((ROOT/f'build/card-{i}.png').read_bytes()) for i in (1,2)],
                  edition_sources={s:fingerprint((ROOT/s).read_bytes().replace(b'\r\n',b'\n'))
                                   for s in ('src/edition.py','paper/film.typ')})
    start=time.perf_counter()
    frame=0
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc, \
            (run_dir/'steps.jsonl').open('w',encoding='utf-8') as trail, \
            (run_dir/'video.rgb').open('wb') as thumbs:
        for i,row in enumerate(rows):
            j=i*STRIDE
            if j:
                f.step(emit=False)
                f.step()
                expected=320 if j<=144 else 160
                assert row['samples']==expected
                camera.ray['count']=expected
                buf=camera.draw(plate)
            else:
                buf=card.tobytes()
            assert c.error=='GL_NO_ERROR'
            assert row['frame']==frame
            actual=field_record(f)
            for key,val in actual.items():
                assert val==row[key],(j,key,val,row[key])
            row['rgba']=fingerprint(buf)
            im=Image.frombytes('RGBA',(W,H),buf)
            thumbs.write(im.reduce(20).convert('RGB').tobytes())
            print(json.dumps(row),file=trail,flush=True)
            for _ in range(row['repeat']):
                proc.stdin.write(buf)
                frame+=1
            if j in (32,96,320,512,768,1536):
                im.convert('RGB').save(run_dir/f'plate-{j:04d}.jpg',quality=97,subsampling=0)
            if j<=6 or j%24==0:
                t=time.perf_counter()-start
                print(j,frame,round(t,1),'s',flush=True)
        proc.stdin.close()
        assert proc.wait()==0
    assert frame==OPEN+STEPS//STRIDE+HOLD==960
    assert module_hashes()==prior['hashes']
    with partial.open('rb') as stream:
        report['sha256']=hashlib.file_digest(stream,'sha256').hexdigest()
    report.update(frames=frame,elapsed_s=time.perf_counter()-start,file_bytes=partial.stat().st_size,
                  grid_matches=len(rows))
    (run_dir/'run.json').write_text(json.dumps(report,indent=2)+'\n')
    partial.rename(video)
    print('valid',report['sha256'],frame,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('run_dir',type=Path)
    ap.add_argument('proof',type=Path,nargs='?',default=ROOT/'proof')
    args=ap.parse_args()
    run(args.run_dir,args.proof)
