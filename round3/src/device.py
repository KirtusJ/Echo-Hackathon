from pathlib import Path
import time
import moderngl as gl
import numpy as np
from physics import Initial, Pilot, PILOT_STEP

BASE=Path(__file__).parent


def source(name,**defs):
    code=(BASE/name).read_text(encoding='utf-8')
    return code.replace('#version 430','#version 430\n'+'\n'.join(
                    '#define '+k+' '+str(v) for k,v in defs.items()))


def context():
    c=gl.create_standalone_context(require=430)
    renderer=c.info['GL_RENDERER']
    if any(k in renderer.lower() for k in ('llvmpipe','swiftshader','softpipe','gdi generic','microsoft basic','software')):
        raise RuntimeError('Hardware context required. Got '+renderer)
    return c


class Fluid:
    def __init__(self,c,initial):
        self.c=c
        self.initial=initial
        n=self.n=initial.n
        self.rotation=c.compute_shader(source('modes.comp'))
        self.fft=c.compute_shader(source('fft.comp',SIDE=n,HALF_SIDE=n//2,BITS=n.bit_length()-1))
        f=np.arange(n//2)*(2*np.pi/n)
        self.fft['tw'].write(np.stack([np.cos(f),np.sin(f)],axis=-1).astype('f4').tobytes())
        src=np.empty((n,n,n,4),'f4')
        src[...,0]=initial.zeta.real
        src[...,1]=initial.zeta.imag
        src[...,2]=initial.omega
        src[...,3]=initial.mask
        self.data=c.buffer(src.tobytes())
        self.phase=c.buffer(reserve=n**3*8)
        self.spectrum=c.buffer(reserve=n**3*8)
        self.volume=c.texture3d((n,n,n),1,dtype='f4')
        self.volume.filter=(gl.LINEAR,gl.LINEAR)
        self.volume.repeat_x=self.volume.repeat_y=self.volume.repeat_z=True
        self.reset()

    def reset(self):
        self.pilot=Pilot()
        self.phase.write(np.tile(np.array([1,0],dtype='f4'),self.n**3).tobytes())
        self.step(0.)

    def step(self,h=PILOT_STEP,emit=True):
        # Indexed SSBO bindings belong to the context. Another Fluid may
        # have used it since our last dispatch, even on a hidden step.
        self.data.bind_to_storage_buffer(0)
        self.phase.bind_to_storage_buffer(1)
        self.spectrum.bind_to_storage_buffer(2)
        new=self.pilot.turn(h)
        p=self.rotation
        p['du']=new.u-self.pilot.u
        p['u']=new.u
        p['emit_field']=int(emit)
        p.run(group_x=self.n**3//256)
        self.c.memory_barrier()
        self.pilot=new
        if emit:
            self.volume.bind_to_image(0,read=False,write=True)
            for a in range(3):
                self.fft['axis']=a
                self.fft.run(self.n,self.n)
                self.c.memory_barrier()
        return new

    def read(self):
        return np.frombuffer(self.volume.read(),dtype='f4').reshape((self.n,)*3)

    def rotations(self):
        return np.frombuffer(self.phase.read(),dtype='c8').reshape((self.n,)*3)


if __name__=='__main__':
    c=context()
    print(c.info['GL_RENDERER'],c.info['GL_VERSION'],flush=True)
    for n,k in ((32,13),(64,29),(128,44)):
        t=time.perf_counter()
        ini=Initial(n,cut=k)
        app=Fluid(c,ini)
        print(n,'init',round(time.perf_counter()-t,3),np.max(abs(app.read())),flush=True)
        for h in (0.001,0.027,0.55,0.99):
            pilot=app.step(h)
            a=app.read()
            e=ini.reference(pilot.u)
            print('t',round(pilot.t,8),'rms',a.std(),ini.rms(pilot.u),'relative L2',np.sqrt(np.mean((a-e)**2))/e.std(),'max abs',abs(a-e).max(),c.error,flush=True)
        app.reset()
        t=time.perf_counter()
        for j in range(30):
            app.step()
        c.finish()
        print(n,'ms/step',(time.perf_counter()-t)/.030,flush=True)
