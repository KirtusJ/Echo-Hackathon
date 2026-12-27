"""GPU view of a comoving periodic patch. No physical observer or photon model."""
import math
import time
from pathlib import Path
from PIL import Image
from device import source, Fluid, Initial, context, gl, BASE


class View:
    def __init__(self,fluid,w,h,count,brightness=1.):
        self.w,self.h=w,h
        self.fluid=fluid
        c=self.c=fluid.c
        n=fluid.n
        self.mat=c.compute_shader(source('material.comp'))
        self.mat['contrast']=0
        self.mat['light']=(-.48,.8,-.36)
        self.mat['dx']=1/n
        self.tex=c.texture3d((n,)*3,4,dtype='f2')
        self.tex.filter=(gl.LINEAR,gl.LINEAR)
        self.tex.repeat_x=self.tex.repeat_y=self.tex.repeat_z=True
        self.zoom=c.compute_shader(source('zoom.comp'))
        self.zoom['grid']=0
        self.zoomtex=[]
        shape=[n,n,n]
        for axis in range(3):
            shape[axis]*=2
            buf=c.texture3d(tuple(shape),4,dtype='f2')
            buf.filter=(gl.LINEAR,gl.LINEAR)
            buf.repeat_x=buf.repeat_y=buf.repeat_z=True
            self.zoomtex.append(buf)
        self.ray=c.program(vertex_shader=source('full.vert'),fragment_shader=source('volume.frag'))
        self.ray['viewport']=w,h
        self.ray['medium']=0
        self.ray['count']=count
        self.ray['dx']=.5/n
        self.finish=c.program(vertex_shader=source('full.vert'),fragment_shader=source('finish.frag'))
        self.finish['raw']=0
        self.finish['overlay']=1
        self.finish['brightness']=brightness
        self.trace=c.vertex_array(self.ray,[])
        self.display=c.vertex_array(self.finish,[])
        self.light=c.texture((w,h),4,dtype='f2')
        self.light.repeat_x=self.light.repeat_y=False
        self.title=c.texture((w,h),4)
        self.title.write(bytes(w*h*4))
        self.raw=c.framebuffer([self.light])
        self.out=c.framebuffer([c.texture((w,h),4)])

    def draw(self,hud=None,opacity=1.,refresh=True):
        f=self.fluid
        rms=f.initial.rms(f.pilot.u)
        if refresh:
            f.volume.use(0)
            self.tex.bind_to_image(1,read=False,write=True)
            self.mat['gain']=1/max(rms,.1)
            self.mat.run(*([f.n//4]*3))
            self.c.memory_barrier()
            inp=self.tex
            for i,buf in enumerate(self.zoomtex):
                inp.use(0)
                buf.bind_to_image(1,read=False,write=True)
                self.zoom['stride3']=tuple(int(i==k) for k in range(3))
                self.zoom.run(*(d//k for d,k in zip(inp.size,(8,4,4))))
                self.c.memory_barrier()
                inp=buf
            inp.use(0)
            self.raw.use()
            self.ray['a']=f.pilot.u
            self.trace.render(vertices=3)
            self.light.build_mipmaps(0,6)
        self.out.use()
        self.light.use(0)
        if hud is not None:
            hud(self.title,f.pilot,rms)
        self.title.use(1)
        self.finish['opacity']=opacity
        self.display.render(vertices=3)
        return self.out.read(components=4,alignment=1)


if __name__=='__main__':
    import sys
    from typeplate import Plate
    c=context()
    f=Fluid(c,Initial())
    w=int(sys.argv[1])
    h=w*9//16
    view=View(f,w,h,int(sys.argv[2]))
    hud=Plate(w,h)
    hud.opening().convert('RGB').save(BASE.parent/'build'/'scene-0.jpg',quality=94)
    last=0
    for j in map(int,sys.argv[3:]):
        for k in range(last,j-1):
            f.step(emit=False)
        c.finish()
        t=time.perf_counter()
        if j: f.step()
        buf=view.draw(hud)
        print(j,round(time.perf_counter()-t,3),c.error,flush=True)
        Image.frombytes('RGBA',(w,h),buf).convert('RGB').save(BASE.parent/'build'/f'scene-{j}.jpg',quality=94)
        last=j
