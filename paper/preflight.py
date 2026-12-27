"""Inspect the publication PDF for page breaks, lost glyphs and broken source links.
Usage: python paper/preflight.py release/ECHO.pdf [--expect 36]. Requires PyMuPDF.
This script cannot judge typography. Inspect the rendered pages as well.
"""
import argparse
import re
from pathlib import Path
import pymupdf

parser = argparse.ArgumentParser()
parser.add_argument('pdf')
parser.add_argument('--expect', type=int)
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
doc = pymupdf.open(args.pdf)
base = 'https://github.com/KirtusJ/Echo-Hackathon/blob/main/'
issues = []
links = set()
if args.expect and len(doc) != args.expect:
    issues.append(('count', len(doc), args.expect))
for ix, page in enumerate(doc):
    spans = [s for block in page.get_text('dict', flags=pymupdf.TEXTFLAGS_DICT & ~pymupdf.TEXT_PRESERVE_IMAGES)['blocks']
             for line in block.get('lines', []) for s in line['spans'] if s['text'].strip()]
    content = [s for s in spans if 47 < s['origin'][1] < 767]
    top = min((s['origin'][1] for s in content), default=0)
    bottom = max((s['bbox'][3] for s in content), default=0)
    print(f'{ix+1:02d}  {top:3.0f}..{bottom:3.0f}  {len(spans):4d}  {content[0]["text"][:49] if content else "-"}')
    if ix and not any(re.search(fr'^{ix:02}\s*/', s['text'].strip()) for s in content):
        issues.append((ix+1, 'unplanned page or section number'))
    if ix and not any(s['text'].strip() == f'{ix+1:02d}' for s in spans if s['origin'][1] > 765):
        issues.append((ix+1, 'footer'))
    for s in spans:
        x,y,u,v = s['bbox']
        if x < 0 or u > page.rect.width or y < 0 or v > page.rect.height:
            issues.append((ix+1,'outside page',s['text'][:36]))
        if ix and y>40 and v<765 and (x<42 or u>559):
            issues.append((ix+1,'margin',s['text'][:45],round(x),round(u)))
        if '\ufffd' in s['text'] or '\0' in s['text']:
            issues.append((ix+1,'text extraction',s['text'][:32]))
    for a in page.get_links():
        url = a.get('uri')
        if url:
            links.add(url)
            if url.startswith(base) and not (root/url[len(base):].split('#')[0]).is_file():
                issues.append((ix+1,'missing source',url))
print(len(links), 'distinct links',len(issues),'issues')
for i in issues[:30]: print(*i)
raise SystemExit(int(bool(issues)))
