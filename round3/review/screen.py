"""Recheck the distributed movie on a CPU with no intermediate RGB files."""
from decode import (BASE, FF, STAMP_FONT, ImageFont, mask, digit_separation,
                    clock, check_pts)
from pathlib import Path
import json
import hashlib
import numpy as np
import subprocess

if not __debug__:
    raise RuntimeError('Run checks with assertions enabled')


def main():
    movie=BASE/'release/ECHO-III.mp4'
    expected=json.loads((BASE/'review/vermilion.json').read_text())
    with movie.open('rb') as src:
        assert hashlib.file_digest(src,'sha256').hexdigest()==expected['sha256']
    assert check_pts(movie,960)==expected['pts_unit']
    # Use the nominal schedule directly, independent of steps.jsonl.
    labels=[clock(j) for j in range(2,1537,2)]
    font=ImageFont.truetype(str(STAMP_FONT),94,layout_engine=ImageFont.Layout.BASIC)
    masks=[mask(v,font) for v in labels]
    assert len(set(labels))==768
    bound=digit_separation(labels,masks)
    assert bound==expected['stamp_distance_lower_bound'] and bound>0
    filt='crop=720:120:144:1910,scale=in_color_matrix=bt709,format=rgb24'
    cmd=[FF,'-v','error','-xerror','-nostdin','-threads','3','-i',str(movie),
         '-filter_threads','2','-vf',filt,'-fps_mode','passthrough','-pix_fmt','rgb24',
         '-f','rawvideo','pipe:1']
    counts=[]
    with subprocess.Popen(cmd,stdout=subprocess.PIPE) as p:
        for frame in range(960):
            raw=p.stdout.read(720*120*3)
            rgb=np.frombuffer(raw,dtype=np.uint8).reshape(120,720,3).astype('f4')
            if frame<120:
                continue
            k=min(frame-120,767)
            stamp=(.2126*rgb[:,:,0]+.7152*rgb[:,:,1]+.0722*rgb[:,:,2])>127
            d=int(np.count_nonzero(stamp!=masks[k]))
            counts.append(d)
            assert 2*d<bound,(frame,labels[k],d)
        assert not p.stdout.read(1) and p.wait()==0
    assert len(counts)==840
    print('960 frames. All 840 positive-time stamps separated.')
    print('Worst errors in pixels. Local',max(counts),'archive',expected['clock_worst_error_pixels'])
    print('Template distance lower bound',bound)


if __name__=='__main__':
    main()
