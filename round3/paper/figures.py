"""Vector plots in report units. Generate from the trajectory written by film.py."""
from pathlib import Path
import json
import math
import sys

folder=Path(__file__).resolve().parent
sun='#b8341f'
air='#191817'
smoke='#baa69a'
pale='#463f3b'
white='#191817'

def output(name,h,items):
    (folder/(name+'.svg')).write_text(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1272" height="{h*2}" viewBox="0 0 636 {h}">\n'
        +'\n'.join(items)+'\n</svg>\n',encoding='utf-8')


def label(x,y,txt,c=pale,font=9,anchor='start'):
    return f'<text x="{x}" y="{y}" fill="{c}" font-family="IBM Plex Mono" font-size="{font}" text-anchor="{anchor}">{txt}</text>'


def line(x,y,x2,y2,col=smoke,width=.6):
    return f'<path d="M{x} {y}L{x2} {y2}" stroke="{col}" fill="none" stroke-width="{width}"/>'


def disk(x,y,r,fill='none',col=smoke,w=.6):
    return f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{r}" stroke="{col}" stroke-width="{w}" fill="{fill}"/>'


def pilot():
    g=[line(0,3,636,3)]
    for i in range(5):
        s=i*math.pi/2
        x=i*131+21
        col=sun if i<=1 else air
        y=41
        a,b=x+15*math.sin(s),y-15*math.cos(s)
        g.extend([disk(x,y,18),line(x,y,a,b,col,1.35),disk(x,y,1.5,col,col),
                  disk(a,b,2.35,col,col),label(x+30,y-2,['0','π/2','π','3π/2','2π'][i],col,11),
                  label(x+30,y+13,['Launch','One second','Reversed','Other leg','Full return'][i],white,8.6)])
    output('clock',67,g)


def trace(rows):
    # Horizontal coordinate is the uniform production step. Show physical readings
    # explicitly. A second axis gives one fixed signed cell, with no optical map.
    def X(j): return 48+j*568/1536
    def Y(y): return 146-y*.70
    g=[label(1,10,'DENSITY CONTRAST   /   ppm',pale),
       label(614,10,'CELL   (59, 68, 52)   /   x y z',sun,9,'end')]
    for a in [-50,0,50,100,150]:
        y=Y(a)
        if y<17: continue
        g.extend([label(38,y+3,str(a),pale,9,'end'),line(48,y,616,y,smoke if a else pale,.48)])
    for j,txt in [(0,'0'),(256,'0.067'),(512,'0.250'),(768,'0.500'),(1024,'0.750'),(1280,'0.933'),(1536,'1 s')]:
        x=X(j)
        g.extend([line(x,20,x,181,smoke,.48),label(x,198,txt,pale,9,'middle')])
    rms=' '.join(f'{X(r["j"]):.2f},{Y(r["rms_ppm"]):.3f}' for r in rows)
    g.append(f'<polyline fill="none" stroke="{air}" stroke-width="1.2" points="{rms}"/>')
    g.append(label(318,10,'GLOBAL RMS',air,9,'middle'))
    pts=' '.join(f'{X(r["j"]):.2f},{Y(r["signed_probe_ppm"][0]):.3f}' for r in rows)
    g.append(f'<polyline fill="none" stroke="{sun}" stroke-width="1.45" points="{pts}"/>')
    for r in rows:
        if r['j']%256==0:
            g.append(disk(X(r['j']),Y(r['signed_probe_ppm'][0]),2.25,white,white))
    lo=min(r["signed_probe_ppm"][0] for r in rows)
    hi=max(r["signed_probe_ppm"][0] for r in rows)
    print('probe range',lo,hi)
    assert -50<=lo<=hi<=180
    output('trace',205,g)


def main(run):
    rows=list(map(json.loads,(run/'steps.jsonl').read_text().splitlines()))
    pilot()
    trace(rows)

if __name__=='__main__': main(Path(sys.argv[1]))
