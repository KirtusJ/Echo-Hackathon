"""Run from the root of the edition. Checks direct PDF geometry, directions and source values."""
import fitz, csv, xml.etree.ElementTree as ET
from pathlib import Path
from math import isclose
for item,expected in [('Return',2),('Design',4)]:
    doc=fitz.open('ECHO-'+item+'.pdf')
    assert len(doc)==6 and 'ECHO' in doc.metadata['title']
    links={p['uri'] for page in doc for p in page.get_links() if 'uri' in p}
    assert len(links)>=expected,links
    print(item,doc.metadata['title'],len(doc),'pages',sorted(links))
    for i,p in enumerate(doc):
        assert p.rect==fitz.Rect(0,0,600,750)
        words=p.get_text('words')
        assert words and all(0<=x[0]<x[2]<=601 and 0<=x[1]<x[3]<=751 for x in words)
        print('Page',i+1, len(words),'words',len(p.get_drawings()),'vector objects')
        if i>0:
            last=max(a[3] for a in words if a[1]<696)
            assert last < 699, last
        if i==0:assert 'ECHO' in p.get_text()
q=fitz.open('ECHO-Return.pdf')
paths=q[2].get_drawings()
segs=[x for x in paths if x['type']=='s' and 1.56<x['width']<1.59]
print('Found',len(segs),'grid strokes')
rows=list(csv.reader(open('figures/arrivals.csv')))[1:]
groups=list(ET.parse('figures/directions.svg').getroot())[:-1]
assert len(groups)==len(rows)==len(segs)==256
p=[(3,4)]
for _ in range(8):
    p=[u for a,b in p for u in ((a,b),(-b,a))]
for j,((a,b),row,g,s) in enumerate(zip(p,rows,groups,segs)):
    assert list(map(int,row))==[j,a,b]
    assert isclose(float(g[0].attrib['x2']),2.1*a) and isclose(float(g[0].attrib['y2']),-2.1*b)
    op,start,end=s['items'][0]
    assert op=='l'
    assert abs(end.x-start.x-1.575*a)<.01 and abs(end.y-start.y+1.575*b)<.01, (j,s)
print('All 256 direct PDF vectors, SVG vectors and CSV rows agree with the signed binary tree.')

