"""Draw ECHO's two-port comparison. Run beside ../fonts/ using Python 3 with
reportlab, fonttools and pymupdf. No outside files or network are required.
The SVG uses outlined Inter for repeatable print placement. Text remains live
and embedded in the matching vector PDF. The PNG is a paper-colour proof.
"""
from pathlib import Path
from xml.etree import ElementTree as ET
from html import escape
from datetime import datetime
from itertools import combinations
from functools import lru_cache
import os
from reportlab.pdfgen import canvas
from reportlab.pdfbase.ttfonts import TTFont as PdfFont
from reportlab.pdfbase.pdfmetrics import registerFont, stringWidth
from reportlab.lib.colors import HexColor
from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.boundsPen import BoundsPen
import fitz

os.chdir(Path(__file__).resolve().parent)
W,H=1000,420
ink,red,paper='#191817','#B8341F','#F6F3EB'
factor=170*72/25.4/W
media=(W*factor,H*factor)
fonts={}
for name in ('Inter','Bold'):
    filename='../fonts/'+name+'.ttf'
    registerFont(PdfFont(name,filename))
    f=TTFont(filename)
    fonts[name]=(f.getGlyphSet(),f.getBestCmap(),f['head'].unitsPerEm,f['hmtx'])
# Fixed session timestamp makes the PDF repeatable across time zones.
os.environ.setdefault("SOURCE_DATE_EPOCH",str(int(datetime.fromisoformat("2026-12-27T21:00:00+00:00").timestamp())))
c=canvas.Canvas('ports.pdf',pagesize=media,invariant=1,initialFontName='Inter')
c.setTitle("ECHO | Source and root detail at the final merge")
c.setAuthor('ECHO')
c.setCreator('ECHO • draw.py')
c.setSubject("Two calculated cases for p = (3, 4). No observational data.")
c.scale(factor,factor)
svg = ['''<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="420" viewBox="0 0 1000 420" role="img" aria-labelledby="port-title port-description">
<title id="port-title">ECHO. Source and root detail at the final merge</title>
<desc id="port-description">With input p = (3, 4), the aligned contributions L and R each equal p/2. The sum gives p at the source and the difference is zero. Negating slots 128 through 255 makes R equal minus p/2. The sum now vanishes and the difference gives p at the root detail. In both cases total power is 25. The other 254 details vanish. These are model calculations.</desc>''']
bounds=[]
@lru_cache(maxsize=None)
def outline(name,char):
    gs,cmap,upm,hmtx=fonts[name]
    glyph=cmap[ord(char)]
    pen=SVGPathPen(gs)
    gs[glyph].draw(pen)
    bp=BoundsPen(gs)
    gs[glyph].draw(bp)
    return pen.getCommands(),hmtx[glyph][0],bp.bounds

def label(x,y,s,size,bold=False,anchor='left',color=ink,key=''):
    assert size>=19
    name='Bold' if bold else 'Inter'
    width=stringWidth(s,name,size)
    x-=width*{'center':.5,'left':0,'right':1}[anchor]
    c.setFont(name,size)
    c.setFillColor(HexColor(color))
    c.drawString(x,H-y,s)
    uid=f' id="{key}"' if key else ''
    unit=size/fonts[name][2]
    svg.append(f'<g{uid} aria-label="{escape(s)}" fill="{color}" transform="translate({x:g} {y:g}) scale({unit:.10f} {-unit:.10f})">')
    dx=0
    points=[]
    for char in s:
        path,advance,b=outline(name,char)
        if path:
            svg.append(f'<path transform="translate({dx} 0)" d="{path}"/>')
            points.extend([(x+(dx+b[0])*unit,y-b[3]*unit),(x+(dx+b[2])*unit,y-b[1]*unit)])
        dx+=advance
    assert abs(dx*unit-width)<0.02
    svg.append('</g>')
    xx,yy=zip(*points)
    bounds.append((s,min(xx),min(yy),max(xx),max(yy)))
def line(x,y,X,Y,w=1,col=ink,alpha=1,key=''):
    uid=f' id="{key}"' if key else ''
    svg.append(f'<line{uid} x1="{x:g}" y1="{y:g}" x2="{X:g}" y2="{Y:g}" stroke="{col}" stroke-width="{w:g}" opacity="{alpha}"/>')
    c.saveState()
    c.setStrokeColor(HexColor(col))
    c.setStrokeAlpha(alpha)
    c.setLineWidth(w)
    c.line(x,H-y,X,H-Y)
    c.restoreState()
def circle(x,y,r,col=ink,filled=True):
    c.setStrokeColor(HexColor(col))
    c.setFillColor(HexColor(col))
    c.setLineWidth(1.25)
    c.circle(x,H-y,r,stroke=not filled,fill=filled)
    paint=f'fill="{col}"' if filled else f'stroke="{col}" stroke-width="1.25" fill="none"'
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" {paint}/>')
def arrow(x,y,sign,key):
    # The positive endpoint is three units right and four units up.
    col=ink if sign==1 else red
    dx,dy=sign*0.6,sign*(-0.8)
    X,Y=x+dx*45,y+dy*45
    circle(x,y,45,ink,False)
    circle(x,y,4.3,col)
    line(x,y,X,Y,3.5,col,key=key)
    for side in [1,-1]:
        line(X-14*dx+side*8*dy,Y-14*dy-side*8*dx,X,Y,3.5,col)
    circle(X,Y,3,col)

line(3,3,997,3,2)
for x,title,sub,anchor in [(5,'Input','p = (3, 4)','left'),(228,'First half','L','center'),(389,'Second half','R','center'),(501,'Source','L + R','left'),(700,'Root detail','L − R','left'),(990,'Total','power','right')]:
    label(x,34,title,23,True,anchor)
    label(x,65,sub,21,False,anchor)
line(3,84,997,84,1.4)
for i,(name,change,tag) in enumerate([('Clean','Unchanged','clean'),('Half-turn','Slots 128–255','half')]):
    y=165+166*i
    label(5,y-3,name,27,True)
    label(5,y+30,change,20)
    for side,x,sgn in [('left',228,1),('right',389,1-2*i)]:
        arrow(x,y-14,sgn,tag+'-'+side)
        label(x,y+62,'p/2' if sgn==1 else '−p/2',21,False,'center',ink if sgn==1 else red,tag+'-'+side+'-value')
    for j,(port,x) in enumerate([('source',501),('detail',700)]):
        live=i==j
        label(x,y-12,'(3, 4)' if live else '(0, 0)',26,live,key=tag+'-'+port+'-pair')
        line(x,y+23,x+110,y+23,1.5,ink,.55)
        if live: line(x,y+23,x+110,y+23,13,red,key=tag+'-'+port+'-bar')
        else: line(x,y+17,x,y+29,2.25,ink)
        label(x+157,y+31,'25' if live else '0',24,live,'right',red if live else ink,tag+'-'+port+'-power')
    label(990,y+13,'25',35,True,'right',ink,tag+'-total')
line(3,249,997,249,1,ink,.55)
line(3,417,997,417,2)
for s,x,y,X,Y in bounds:
    assert 0<x<X<W and 0<y<Y<H, (s,x,y,X,Y)
for a,b in combinations(bounds,2):
    assert min(a[3],b[3])-max(a[1],b[1])<0 or min(a[4],b[4])-max(a[2],b[2])<0,(a,b)
c.showPage()
c.save()
Path('ports.svg').write_text('\n'.join(svg+['</svg>','']),encoding='utf-8')
pdf=fitz.open('ports.pdf')
assert len(pdf)==1 and not pdf[0].get_images()
assert abs(pdf[0].rect.width*25.4/72-170)<0.001
texts=[s[0] for s in bounds]
pdftext=pdf[0].get_text().splitlines()
assert all(text in pdftext for text in texts),(pdftext,texts)
assert all(pdf.extract_font(entry[0])[3] for entry in pdf[0].get_fonts())
root=ET.parse('ports.svg').getroot()
assert root.attrib['viewBox']=='0 0 1000 420'
assert [g.attrib['aria-label'] for g in root if 'aria-label' in g.attrib] == texts
assert min(span['size'] for block in pdf[0].get_text('dict')['blocks'] for line in block['lines'] for span in line['spans']) >= 9
proof=fitz.open()
page=proof.new_page(width=media[0],height=media[1])
page.draw_rect(page.rect,fill=tuple(v/255 for v in bytes.fromhex(paper[1:])),color=None)
page.show_pdf_page(page.rect,pdf,0)
page.get_pixmap(matrix=fitz.Matrix(2/factor,2/factor)).save('ports.png')
print(f'PASS: 170 mm vector PDF. {len(bounds)} label outlines fit the artboard with no mutual overlap.')
