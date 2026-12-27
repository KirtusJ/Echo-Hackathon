"""Finish a single corrected cut. Select an IDR splice on the original stream.
Do not re-encode the unaltered tail. Keep original packet timestamps and grid hashes.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import av
from film import W,H,Plate,encoder,OPEN,fingerprint,module_hashes,STRIDE,PICKS


def packets(path):
    with av.open(str(path)) as file:
        s=file.streams.video[0]
        assert s.time_base==Fraction(1,12288)
        return s.codec_context.extradata,[(p.pts,p.dts,p.duration,p.is_keyframe,
            fingerprint(bytes(p))) for p in file.demux(s) if p.pts is not None]


def exact(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def join(intro,orig,stop,dest):
    a,front=packets(intro)
    b,back=packets(orig)
    assert a==b and len(front)==stop
    assert back[stop][3] and back[stop][0]==512*stop
    seq=front+back[stop:]
    assert [row[1] for row in seq]==[512*(i-1) for i in range(len(seq))]
    assert sorted(row[0] for row in seq)==[512*i for i in range(len(seq))]
    with av.open(str(orig)) as src,av.open(str(intro)) as early, \
        av.open(str(dest),'w',options={'movflags':'+faststart'}) as dst:
        out=dst.add_stream_from_template(src.streams.video[0])
        out.time_base=src.streams.video[0].time_base
        dst.metadata.update(title='ECHO III | The first second',
                            comment='Fictional Big Bang. Signed radiation contrast, false colour.')
        for f,lo,hi in [(early,0,stop),(src,stop,len(seq))]:
            for idx,p in enumerate(f.demux(f.streams.video[0])):
                if lo<=idx<hi:
                    assert p.pts is not None
                    p.stream=out
                    dst.mux(p)
    e,test=packets(dest)
    assert e==b and test==seq


def main(run,prefix,out):
    out.mkdir(exist_ok=True,parents=True)
    rep=json.loads((run/'run.json').read_text())
    rows=list(map(json.loads,(run/'steps.jsonl').read_text().splitlines()))
    original=run/'ECHO-III.mp4'
    assert rep['hashes']==module_hashes() and rep['sha256']==exact(original)
    assert rep['samples']==160 and rep['frames']==960
    _,pack=packets(original)
    keys=[i for i,(pts,dts,du,key,_) in enumerate(pack) if key and pts==i*512]
    best=max(int(p.stem.split('-')[1]) for p in prefix.glob('step-*.json'))
    cuts=[c for c in keys if OPEN+32<=c<=OPEN+best//STRIDE]
    print('keys',keys,'eligible',cuts,flush=True)
    stop=max(cuts)
    count=(stop-OPEN)*STRIDE
    print('Last refined step',count,'at 320 samples',flush=True)
    front=prefix/'front.mp4'
    cmd=encoder(front,W,H,'qsv')
    thumbs=bytearray((run/'video.rgb').read_bytes())
    size=192*108*3
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        card=Plate(W,H).opening().tobytes()
        assert fingerprint(card)==rows[0]['rgba']
        for i in range(OPEN):
            proc.stdin.write(card)
        for j in range(2,count+1,2):
            path=prefix/f'step-{j:04d}'
            row=rows[j//2]
            cert=json.loads(path.with_suffix('.json').read_text())
            assert row['j']==j==cert['j'] and row['grid']==cert['grid'] and cert['samples']==320
            buf=path.with_suffix('.rgba').read_bytes()
            assert len(buf)==W*H*4 and fingerprint(buf)==cert['rgba']
            row['rgba']=cert['rgba']
            proc.stdin.write(buf)
            thumbs[size*(j//2):size*(j//2+1)]=path.with_suffix('.rgb').read_bytes()
        proc.stdin.close()
        assert proc.wait()==0
    dest=out/'ECHO-III.partial.mp4'
    join(front,original,stop,dest)
    (out/'video.rgb').write_bytes(thumbs)
    for j in PICKS:
        base=f'plate-{j:04d}.jpg'
        src=prefix/f'step-{j:04d}.jpg' if j<=count else run/base
        shutil.copyfile(src,out/base)
        field=f'field-{j:04d}.npy'
        shutil.copyfile(run/field,out/field)
    with (out/'steps.jsonl').open('w') as trail:
        for row in rows:
            row['samples']=0 if row['j']==0 else (320 if row['j']<=count else 160)
            print(json.dumps(row),file=trail)
    rep['first_pass']={k:rep.pop(k) for k in ('file_bytes','sha256','elapsed_s')}
    rep.update(sha256=exact(dest),file_bytes=dest.stat().st_size)
    rep['repair']=dict(through_step=count,last_replaced_frame=stop-1,splice_frame=stop,
        samples=320,source_keys=keys,packet_equality=True,pyav=av.__version__,
        scripts={p:fingerprint(Path(__file__).with_name(p).read_bytes().replace(b'\r\n',b'\n'))
                 for p in ('polish.py','refine.py')})
    (out/'run.json').write_text(json.dumps(rep,indent=2)+'\n')
    dest.replace(out/'ECHO-III.mp4')
    print('Finished',rep['file_bytes'],rep['sha256'],flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for name in ('run','prefix','out'): ap.add_argument(name,type=Path)
    main(**vars(ap.parse_args()))
