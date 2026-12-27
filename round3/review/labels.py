"""Read the four lower labels in the public MP4. No GPU or intermediate frames.

Follow the limited-range Y-plane check suggested in GitHub issue 15. Compute
each pairwise distance from disjoint strips of the actual template masks.
"""
import hashlib
import json
import math
import subprocess
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
import numpy as np
from decode import FF,BASE,STAMP_FONT,check_pts

# Left edge, crop width, font pixel size, nominal Y' above video black
LENSES=[(144,680,94,195),(1202,600,68,219),(2092,680,68,219),(2992,612,68,184)]
NAMES=['proper_time','box','sound_horizon','rms']


def labels(j,rms):
    u=math.sin(j*math.pi/3072)
    return [f'{u*u:.7f} s',f'{960000*u:,.0f} km',
            f'{2*299792.458/math.sqrt(3)*u*u:,.1f} km',f'{rms:06.3f} ppm']


def render(label,k,font):
    left,width,size,y=LENSES[k]
    im=Image.new('L',(width,116))
    ImageDraw.Draw(im).text((8,88),label,255,font=font,anchor='ls')
    return np.asarray(im)>127


def separation(masks):
    # The partition is purely spatial. It does not assume equal glyph widths.
    n=len(masks)
    total=np.zeros((n,n),dtype='i4')
    width=masks.shape[2]
    for i in range(0,width,20):
        piece=masks[:,:,i:i+20].reshape(n,-1)
        packed=np.packbits(piece,axis=1)
        classes,codes=np.unique(packed,axis=0,return_inverse=True)
        assert len(classes)<200
        reps=np.unpackbits(classes,axis=1)
        table=np.array([np.count_nonzero(reps!=r,axis=1) for r in reps],dtype='i4')
        code=codes.ravel()
        total+=table[code[:,None],code[None,:]]
    np.fill_diagonal(total,10**8)
    return int(total.min())


def main():
    movie=BASE/'release/ECHO-III.mp4'
    with movie.open('rb') as f:
        h=hashlib.file_digest(f,'sha256').hexdigest()
    assert h==json.loads((BASE/'proof/edition/run.json').read_text())['sha256']
    check_pts(movie,960)
    rows=list(map(json.loads,(BASE/'proof/edition/steps.jsonl').read_text().splitlines()))[1:]
    assert [r['j'] for r in rows]==list(range(2,1537,2))
    values=[labels(r['j'],r['rms_ppm']) for r in rows]
    lookup=[]
    result=dict(sha256=h,timed_frames=840,layout='BASIC',
                rms_reference='recorded CPU spectral prediction',labels={})
    for k,(left,width,size,y) in enumerate(LENSES):
        font=ImageFont.truetype(str(STAMP_FONT),size,layout_engine=ImageFont.Layout.BASIC)
        atlas={v:render(v,k,font) for v in sorted(set(r[k] for r in values))}
        distance=separation(np.stack(list(atlas.values())))
        result['labels'][NAMES[k]]=dict(distinct=len(atlas),min_hamming=distance,worst=0)
        lookup.append(atlas)
        print(NAMES[k],distance,flush=True)
    cmd=[FF,'-v','error','-xerror','-nostdin','-threads','3','-i',str(movie),'-vf',
         'crop=3840:116:0:1910,extractplanes=y','-fps_mode','passthrough',
         '-f','rawvideo','-pix_fmt','gray','pipe:1']
    with subprocess.Popen(cmd,stdout=subprocess.PIPE) as proc:
        for frame in range(960):
            plane=np.frombuffer(proc.stdout.read(3840*116),dtype='u1').reshape(116,3840)
            if frame<120: continue
            target=values[min(frame-120,767)]
            for k,(left,width,size,y) in enumerate(LENSES):
                bit=plane[:,left:left+width]>(16+y/2)
                error=int(np.count_nonzero(bit!=lookup[k][target[k]]))
                r=result['labels'][NAMES[k]]
                r['worst']=max(error,r['worst'])
        assert not proc.stdout.read(1) and proc.wait()==0
    print(result)
    for r in result['labels'].values():
        assert 2*r['worst']<r['min_hamming']
    (BASE/'review/labels.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    main()
