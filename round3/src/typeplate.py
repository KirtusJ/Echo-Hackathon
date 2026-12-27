"""The only non-field graphics are typography, a ring mark and a clock rule."""
from functools import lru_cache
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont
from physics import BOX, ELL
FONTS=Path(__file__).resolve().parents[2]/'art'/'fonts'
WHITE='#ffffff'
BLUE='#aadaff'
GOLD='#ffdf76'
FAINT='#bccbd5'


@lru_cache(None)
def font(kind,size,weight):
    f=ImageFont.truetype(str(FONTS/(kind+'.ttf')),size,layout_engine=ImageFont.Layout.BASIC)
    if weight: f.set_variation_by_axes([weight])
    return f


class Plate:
    def __init__(self,w,h):
        self.w,self.h=w,h
        self.s=w/1920.
        self.bottom=round(880*self.s)
        self.top=round(154*self.s)
        self.header=self.heading()
        self.ready=False

    def lab(self,img,pos,txt,sz,ink=WHITE,weight=0,anchor='ls'):
        f=font('spacegrotesk' if weight else 'ibmplexmono',round(sz*self.s),weight)
        ImageDraw.Draw(img).text(tuple(round(t*self.s) for t in pos),txt,ink,font=f,anchor=anchor)

    def mark(self,img,x,y,k):
        for r,ink in [(1.,WHITE),(.74,BLUE),(.48,GOLD)]:
            xx=(x+(1-r)*k*.66)*self.s
            yy=y*self.s
            radius=r*k*self.s
            ImageDraw.Draw(img).ellipse((xx-radius,yy-radius,xx+radius,yy+radius),
                                         outline=ink,width=max(1,round(k*.067*self.s)))

    def opening(self):
        img=Image.new('RGBA',(self.w,self.h),'black')
        self.mark(img,960,213,63)
        def centre(y,t,sz,ink=WHITE,weight=0):
            self.lab(img,(960,y),t,sz,ink,weight,'ms')
        centre(393,'A   F I C T I O N A L   B I G   B A N G      /     I I I',24,BLUE)
        centre(543,'E C H O',145,WHITE,600)
        centre(633,'The first second',62,WHITE,400)
        centre(798,'t = 0 s',32,GOLD)
        centre(860,'The density diverges. The contrast tends to zero.',33,WHITE,400)
        centre(910,'The radiation equations apply only for t > 0.',30,BLUE,400)
        return img

    def heading(self):
        head=Image.new('RGBA',(self.w,self.top))
        self.mark(head,96,77,26)
        self.lab(head,(145,90),'E C H O',37,WHITE,640)
        self.lab(head,(324,87),'III   /   IDEAL RADIATION    ·    FALSE COLOUR',21,WHITE)
        self.lab(head,(1844,87),'−   Underdense',26,BLUE,530,'rs')
        self.lab(head,(1602,87),'+   Overdense',26,GOLD,530,'rs')
        return head

    def __call__(self,tex,pilot,rms):
        if not self.ready:
            tex.write(self.header.tobytes(),viewport=(0,0,self.w,self.top))
            self.ready=True
        foot=Image.new('RGBA',(self.w,self.h-self.bottom))
        def read(x,label,v,size=34,ink=WHITE):
            self.lab(foot,(x,64),label,20,FAINT)
            self.lab(foot,(x,119),v,size,ink)
        read(76,'PROPER TIME',f'{pilot.t:0.7f} s',47,GOLD)
        read(605,'PHYSICAL BOX SIZE',f'{BOX*pilot.u:,.0f} km')
        r=ELL*BOX*pilot.t
        read(1050,'SOUND HORIZON',f'{r:,.1f} km')
        read(1500,'CONTRAST RMS',f'{rms:06.3f} ppm',34,BLUE)
        g=ImageDraw.Draw(foot)
        x0,x1=round(76*self.s),round(1844*self.s)
        y=round(154*self.s)
        end=x0+round((x1-x0)*pilot.t)
        g.line((x0,y,x1,y),fill='#5f676f',width=round(1.5*self.s))
        g.line((x0,y,end,y),fill=GOLD,width=round(2.5*self.s))
        rad=round(4*self.s)
        g.ellipse((end-rad,y-rad,end+rad,y+rad),fill=WHITE)
        tex.write(foot.tobytes(),viewport=(0,self.bottom,self.w,self.h-self.bottom))
