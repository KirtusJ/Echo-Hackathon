"""One shot from the singular boundary card through the first second."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import sys
import numpy as np
from PIL import Image
from physics import STEPS, FPS, N, CUT, PILOT_STEP
from view import Fluid, Initial, context, View, BASE
from typeplate import Plate

OPEN=5*FPS
HOLD=3*FPS
STRIDE=2
SAMPLES=160
W,H=3840,2160
PICKS=[2,4,6,8,12,16,22,32,48,64,96,128,192,256,320,384,512,640,768,896,1024,1152,1280,1408,1504,1536]
MODULES=['film.py','view.py','typeplate.py','device.py','physics.py','full.vert',
         'fft.comp','modes.comp','material.comp','volume.frag','zoom.comp','finish.frag']


def fingerprint(buf):
    return hashlib.sha256(buf).hexdigest()


def module_hashes():
    return {f:fingerprint((BASE/f).read_bytes().replace(b'\r\n',b'\n')) for f in MODULES}


def field_record(f):
    d=f.read()
    if not np.isfinite(d).all():
        raise ValueError('non-finite field')
    probe=d[(52,66,54,78,15,55),(68,43,55,79,46,108),(59,45,76,90,108,114)]
    return dict(**f.pilot.measures(),rms_ppm=f.initial.rms(f.pilot.u),
                minimum=float(d.min()),maximum=float(d.max()),
                signed_probe_ppm=probe.tolist(),grid=fingerprint(d))


def encoder(path,w,h,codec):
    if codec=='qsv':
        options=['-c:v','h264_qsv','-preset','slower','-global_quality','17']
        fmt='nv12'
    else:
        options=['-c:v','libx264','-preset','veryfast','-threads','4','-crf','15']
        fmt='yuv420p'
    return [os.getenv('FFMPEG','ffmpeg'),'-hide_banner','-nostdin','-loglevel','error',
            '-y','-f','rawvideo','-pixel_format','rgba','-video_size',f'{w}x{h}',
            '-framerate',str(FPS),'-i','pipe:0','-an','-vf',
            'scale=out_color_matrix=bt709:out_range=tv,format='+fmt,
            *options,'-g','48','-color_primaries','bt709','-colorspace','bt709',
            '-color_trc','bt709','-color_range','tv',
            '-metadata','title=ECHO III | The first second',
            '-metadata','comment=Fictional Big Bang. Signed radiation contrast, false colour.',
            '-movflags','+faststart',str(path)]


def run(args):
    dest=args.destination
    dest.mkdir(parents=True,exist_ok=True)
    clip=dest/'ECHO-III.mp4'
    if clip.exists(): raise FileExistsError(clip)
    w=args.width
    h=w*9//16
    c=context()
    f=Fluid(c,Initial())
    camera=View(f,w,h,args.samples)
    plate=Plate(w,h)
    cmd=encoder(dest/'ECHO-III.partial.mp4',w,h,args.codec)
    report=dict(renderer=c.info['GL_RENDERER'],vendor=c.info['GL_VENDOR'],
                version=c.info['GL_VERSION'],python=sys.version.split()[0],numpy=np.__version__,
                hashes=module_hashes(),side=N,cut=CUT,frequency_count=int(f.initial.mask.sum()),
                zeta=fingerprint(f.initial.zeta),h=PILOT_STEP,steps=STEPS,
                width=w,height=h,samples=args.samples,encoder=cmd[1:-1],
                rate=FPS,stride=STRIDE,open=OPEN,hold=HOLD,benchmark=bool(args.bench))
    print(report['renderer'],report['version'],w,h,args.samples,args.codec,flush=True)
    def checkpoint():
        (dest/'run.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    checkpoint()
    process=subprocess.Popen(cmd,stdin=subprocess.PIPE)
    frame=0
    start=time.perf_counter()
    def write(buf,reps=1):
        nonlocal frame
        for _ in range(reps):
            process.stdin.write(buf)
        frame+=reps
    def thumb(buf):
        return Image.frombytes('RGBA',(w,h),buf).reduce(w//192).convert('RGB')
    try:
        with (dest/'steps.jsonl').open('w',encoding='utf-8') as trail, (dest/'video.rgb').open('wb') as ref:
            if not args.bench:
                buf=plate.opening().tobytes()
                rec=dict(j=0,frame=0,repeat=OPEN,**field_record(f),rgba=fingerprint(buf))
                print(json.dumps(rec),file=trail,flush=True)
                write(buf,OPEN)
                ref.write(thumb(buf).tobytes())
            t=time.perf_counter()
            for j in range(1,STEPS+1):
                show=(j%STRIDE==0)
                f.step(emit=show)
                if not show: continue
                row=field_record(f)
                buf=camera.draw(plate)
                if c.error!='GL_NO_ERROR': raise RuntimeError('GL failure at step '+str(j))
                copies=1+(HOLD if j==STEPS else 0)
                rec=dict(j=j,frame=frame,repeat=copies,**row,rgba=fingerprint(buf))
                print(json.dumps(rec),file=trail,flush=True)
                ref.write(thumb(buf).tobytes())
                write(buf,copies)
                if not args.bench and j in PICKS:
                    im=Image.frombytes('RGBA',(w,h),buf).convert('RGB')
                    im.save(dest/f'plate-{j:04}.jpg',quality=97,subsampling=0)
                    np.save(dest/f'field-{j:04}.npy',f.read())
                if j<=10 or j%24==0 or args.bench:
                    elapsed=time.perf_counter()-t
                    print(j,frame,round(elapsed,2),'sec/frame',round(elapsed*STRIDE/j,3),
                          'ETA min',round(elapsed*(STEPS/j-1)/60,2),flush=True)
                if args.bench and j>=args.bench*STRIDE: break
    finally:
        process.stdin.close()
        if process.wait()!=0: raise RuntimeError('encoding failed')
    if not args.bench:
        assert frame==OPEN+STEPS//STRIDE+HOLD
        assert module_hashes()==report['hashes']
    clip.with_suffix('.partial.mp4').rename(clip)
    report.update(frames=frame,elapsed_s=time.perf_counter()-start,file_bytes=clip.stat().st_size)
    with clip.open('rb') as src:
        report.update(sha256=hashlib.file_digest(src,'sha256').hexdigest())
    checkpoint()
    print('closed',frame,'frames',report['elapsed_s'],'seconds',report['file_bytes'],'bytes',flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('destination',type=Path)
    ap.add_argument('--codec',choices=['qsv','cpu'],default='cpu')
    ap.add_argument('--width',type=int,choices=[1920,2688,3072,3456,3840],default=W)
    ap.add_argument('--samples',type=int,default=SAMPLES)
    ap.add_argument('--bench',type=int,default=0,help='Time n evolving frames only')
    run(ap.parse_args())
