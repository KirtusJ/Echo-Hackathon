from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen
from pathlib import Path
f=TTFont("fonts/Bodoni.ttf")
g=f.getGlyphSet()
U=f["head"].unitsPerEm
cap=f["OS/2"].sCapHeight
print(U,cap)
letter=[]
x=0
for ch,kerning in zip('ECHO',[.030,.040,.023,0]):
    gl=g[f.getBestCmap()[ord(ch)]]
    p=SVGPathPen(g)
    gl.draw(p)
    from fontTools.pens.boundsPen import BoundsPen
    bp=BoundsPen(g)
    gl.draw(bp)
    a,b,c,d=bp.bounds
    print(ch,a,b,c,d,x)
    letter.append(f'<path transform="translate({x-a} {cap}) scale(1 -1)" d="{p.getCommands()}"/>')
    x+=c-a+int(U*kerning)
def svg(label,body,view,color):
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{view}" fill="{color}" role="img" aria-label="{label}">{body}</svg>'
rose=''.join(f'<path transform="rotate({i*90} 50 50)" d="M50 2A48 48 0 0 1 95.6 35C81 17 56 18 37 39C35 29 39 11 50 2Z"/>' for i in range(4))
for col,suffix in [('#B8341F',''),('#191817','-ink'),('#FFFFFF','-white')]:
    Path('identity/seal'+suffix+'.svg').write_text(svg('ECHO, four turns',rose,'0 0 100 100',col))
    Path('identity/wordmark'+suffix+'.svg').write_text(svg('ECHO',''.join(letter),f'-4 -19 {x+8} {cap+38}',col))
    Path('identity/signature'+suffix+'.svg').write_text(svg('ECHO',f'<g transform="scale({cap/100})" fill="{col}">'+rose+f'</g><g transform="translate({1.28*cap} 0)">'+''.join(letter)+'</g>',f'0 -19 {x+1.28*cap+7} {cap+38}', '#191817' if not suffix else col))
