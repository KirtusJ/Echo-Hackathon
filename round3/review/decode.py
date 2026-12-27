"""Decode every frame. Keep the clock comparison separate from the overview colour test."""
import argparse
import hashlib
import json
import math
import os
from fractions import Fraction
from pathlib import Path
import re
import subprocess as sp
import sys
import numpy as np
from PIL import Image, ImageDraw, ImageFont

BASE=Path(__file__).resolve().parents[1]
FF=os.getenv("FFMPEG","ffmpeg")
STAMP_FONT=BASE.parent/'art/fonts/ibmplexmono.ttf'


def check_pts(movie,frames):
    stream=sp.check_output([FF,'-nostdin','-v','error','-copyts','-i',str(movie),
      '-map','0:v:0','-c:v','copy','-f','framecrc','-']).decode('ascii')
    assert '#dimensions 0: 3840x2160' in stream and '#codec_id 0: h264' in stream
    unit=Fraction(re.search(r'#tb 0: (\d+/\d+)',stream).group(1))
    packets=[list(map(int,s.split(',')[:4])) for s in stream.splitlines() if s.startswith('0,')]
    assert len(packets)==frames
    assert all(n[3]*unit==Fraction(1,24) for n in packets)
    assert all(t*unit==Fraction(i,24) for i,t in enumerate(sorted(p[2] for p in packets)))
    return str(unit)


def clock(j):
    # Read the intended physical time directly from the logical step.
    return f'{math.sin(math.pi*j/3072)**2:0.7f} s'


def mask(label,font):
    image=Image.new('L',(720,120))
    ImageDraw.Draw(image).text((8,88),label,227,font=font,anchor='ls')
    return np.array(image)>127


def digit_separation(labels,masks):
    # A lower bound using disjoint subrectangles wholly within the digits.
    # Check that position and digit determine the pixels before summing distances.
    mat=np.zeros((len(labels),len(labels)),dtype='i4')
    for k in [0,2,3,4,5,6,7,8]:
        variants={}
        ix=np.array([int(l[k]) for l in labels])
        for label,stamp in zip(ix,masks):
            cell=stamp[:,10+56*k:62+56*k]
            if label in variants: assert np.array_equal(cell,variants[label])
            variants[label]=cell
        costs=np.zeros((10,10),dtype='i4')
        for x,m in variants.items():
            for y,n in variants.items():
                costs[x,y]=np.count_nonzero(m!=n)
        mat+=costs[ix[:,None],ix[None,:]]
    np.fill_diagonal(mat,2**30)
    return int(mat.min())


def run(args):
    folder=args.run
    movie=folder/'ECHO-III.mp4'
    metadata=json.loads((folder/'run.json').read_text())
    with movie.open('rb') as src:
        assert hashlib.file_digest(src,'sha256').hexdigest()==metadata['sha256']
    rows=list(map(json.loads,(folder/'steps.jsonl').read_text().splitlines()))
    bench=metadata['benchmark']
    if not bench:
        assert metadata['width']==3840 and metadata['height']==2160 and metadata['samples']==160
        assert [a['j'] for a in rows]==list(range(0,1537,2))
        assert [a['repeat'] for a in rows]==[120]+[1]*767+[73]
        assert metadata['frames']==960
    expected=[]
    for i,a in enumerate(rows):
        assert a['frame']==len(expected)
        if a['j']>0: assert f"{a['t']:0.7f} s"==clock(a['j'])
        expected.extend([i]*a['repeat'])
    assert len(expected)==metadata['frames']
    labels=[clock(a['j']) for a in rows]
    assert len(set(labels))==len(labels)
    ffbase=check_pts(movie,len(expected))
    font=ImageFont.truetype(str(STAMP_FONT),94,layout_engine=ImageFont.Layout.BASIC)
    masks=[mask(v,font) for v in labels]
    pos=[i for i,a in enumerate(rows) if a['j']>0]
    bound=digit_separation([labels[i] for i in pos],[masks[i] for i in pos])
    ref=np.fromfile(folder/'video.rgb',dtype='u1').reshape(len(rows),108,192,3)
    # Compare luma calculated from RGB in the stamp ROI and a 192x108 area average in encoded RGB.
    filters=('[0:v]split=2[small][block];'
             '[small]scale=192:108:in_color_matrix=bt709:flags=area,format=rgb24,pad=192:120[ref];'
             '[block]crop=720:120:144:1910,scale=in_color_matrix=bt709,format=rgb24[hud];'
             '[ref][hud]hstack=inputs=2[out]')
    proc=sp.Popen([FF,'-nostdin','-v','error','-xerror','-threads','3','-i',str(movie),
        '-filter_complex_threads','2','-filter_complex',filters,'-map','[out]',
        '-fps_mode','passthrough','-pix_fmt','rgb24','-f','rawvideo','pipe:1'],stdout=sp.PIPE)
    entries=[]
    for frame,i in enumerate(expected):
        chunk=proc.stdout.read(120*912*3)
        buf=np.frombuffer(chunk,dtype='u1').reshape(120,912,3)
        im=buf[:108,:192].astype(np.int16)
        mae=float(abs(im-ref[i]).mean())
        entry=dict(frame=frame,j=rows[i]['j'],mae=mae)
        if rows[i]['j']>0:
            region=buf[:,192:].astype('f4')
            stamp=(.2126*region[:,:,0]+.7152*region[:,:,1]+.0722*region[:,:,2])>127
            assert np.count_nonzero(stamp)>8000
            candidates=[z for z in (i-1,i+1) if z>=0 and z<len(rows) and rows[z]['j']>0]
            error=int(np.count_nonzero(stamp!=masks[i]))
            runner=min(int(np.count_nonzero(stamp!=masks[z])) for z in candidates)
            entry.update(mask_pixels=error,clock_margin=runner-error,
                        neighbor_mae=min(float(abs(im-ref[z]).mean()) for z in candidates))
        entries.append(entry)
    assert not proc.stdout.read(1)
    assert proc.wait()==0
    timed=[v for v in entries if v['j']]
    correct=np.array([v['mae'] for v in entries])
    summary=dict(sha256=metadata['sha256'],frames=len(entries),pts_unit=ffbase,
           distinct_labels=len(set(v['j'] for v in timed)),clock_checks=len(timed),
           stamp_distance_lower_bound=bound,
           clock_min_margin_pixels=min(v['clock_margin'] for v in timed),
           clock_worst_error_pixels=max(v['mask_pixels'] for v in timed),
           adjacent_controls_below_five=sum(v['neighbor_mae']<5 for v in timed),
           avg_RGB_MAE=float(correct.mean()),max_RGB_MAE=float(correct.max()),
           worst_frame=int(correct.argmax()))
    (folder/'decoded.json').write_text(json.dumps(entries,indent=1))
    print(json.dumps(summary,indent=2))
    assert summary['clock_min_margin_pixels']>0 and summary['max_RGB_MAE']<5
    assert 2*summary['clock_worst_error_pixels']<bound
    if not bench:
        out='vermilion.json' if metadata.get('edition')=='vermilion' else 'decoded.json'
        (BASE/'review'/out).write_text(json.dumps(summary,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('run',type=Path)
    run(parser.parse_args())
