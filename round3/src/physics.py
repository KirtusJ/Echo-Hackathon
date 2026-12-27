"""ECHO III. Time is in units of a second. Coordinates are fractions of a comoving period.
All curvature and density contrasts in this module are expressed in parts per million.
"""
from dataclasses import dataclass
import math
import numpy as np

C = 299792.458            # km/s, exact in these units
G = 6.67430e-11            # m^3 kg^-1 s^-2, conventional central value
BOX = 960000.0            # km at a=1, model choice
ELL = 2*C / math.sqrt(3) / BOX
N = 128
CUT = 44
SEED = 301
STEPS = 1536
FPS = 24
PILOT_STEP = math.pi / (2*STEPS)


@dataclass(frozen=True)
class Pilot:
    u: float = 0.
    v: float = 1.

    def turn(self, h=PILOT_STEP):
        ch, sh = math.cos(h), math.sin(h)
        return Pilot(ch*self.u+sh*self.v, ch*self.v-sh*self.u)

    @property
    def t(self):
        return self.u**2

    def measures(self):
        return dict(t=self.t, u=self.u, v=self.v, length_km=BOX*self.u,
                    sound_comoving_km=ELL*BOX*self.u,
                    sound_proper_km=ELL*BOX*self.t,
                    H_per_s=.5/self.t if self.t else None,
                    mass_density_kg_m3=3/(32*math.pi*G*self.t**2) if self.t else None)


def packets(seed=SEED):
    """Amplitude, centre xyz, Gaussian standard deviations xyz. Chosen initial data.
    Three clusters, signed companions and weak, independently placed seed packets.
    No fit to sky observations or to a statistical primordial power spectrum.
    """
    data = [
        ( 58., (.462,.535,.411), (.034,.033,.031)),
        (-41., (.595,.427,.365), (.029,.038,.030)),
        ( 37., (.348,.338,.515), (.041,.031,.038)),
        ( 48., (.703,.617,.613), (.039,.042,.032)),
        (-36., (.255,.632,.443), (.043,.027,.033)),
        ( 25., (.525,.391,.670), (.025,.024,.024)),
        ( 25., (.650,.301,.454), (.038,.019,.033)),
        (-27., (.484,.653,.552), (.028,.034,.026)),
    ]
    rng = np.random.Generator(np.random.PCG64(seed))
    for j in range(88):
        amp = rng.uniform(7.,29.) * (-1 if j%2 else 1)
        centre = rng.uniform(0,1,size=3)
        width = rng.uniform(.022,.048)
        std = np.clip(width*rng.uniform(.77,1.27,size=3),.020,.058)
        data.append((amp,tuple(centre),tuple(std)))
    return data


def seed_grid(n, data):
    """Periodic image sum on the comoving three-torus. Sample locations x=i/n."""
    pos = np.arange(n,dtype=np.float64)/n
    field = np.zeros((n,n,n),np.float64)
    for amp,centre,std in data:
        axes = []
        for x,w in zip(centre,std):
            d = pos-x
            axes.append(sum(np.exp(-.5*((d+k)/w)**2) for k in (-1,0,1)))
        x,y,z = axes
        field += (amp*z[:,None]*y[None,:])[:,:,None] * x[None,None,:]
    return field-field.mean()


class Initial:
    """CPU initialization only. F-order of physical xyz corresponds to C-order of z,y,x."""
    def __init__(self,n=N,data=None,cut=CUT,rough=.56):
        if n & (n-1) or n<8 or n>256 or not (0<cut<n/2):
            raise ValueError('choose power-of-two side 8..256 and a cut below Nyquist')
        self.n, self.cut = n, cut
        self.data = packets() if data is None else data
        seed = seed_grid(n,self.data)
        self.zeta = np.fft.fftn(seed,norm='forward')
        k = np.fft.fftfreq(n,d=1/n)**2
        radius2 = k[:,None,None]+k[None,:,None]+k[None,None,:]
        self.mask = (radius2>0)&(radius2<=cut*cut)
        # An independent real Gaussian component with approximately constant
        # power per log radius, smoothly tapered at high k, then band limited.
        self.rough = rough
        self.packet_zeta = self.zeta.copy()
        self.packet_zeta[~self.mask] = 0j
        if rough:
            rng = np.random.Generator(np.random.PCG64(707))
            white = np.fft.fftn(rng.standard_normal((n,n,n)),norm='ortho')
            self.zeta += rough*white*np.exp(-(radius2/40**2)**2)/(math.sqrt(4*math.pi)*np.maximum(radius2,1.)**.75)
        self.zeta[~self.mask] = 0j
        self.omega = 2*math.pi*ELL*np.sqrt(radius2)
        # Repeated radial frequencies make the rms inexpensive to verify independently.
        self.shell_power = np.bincount(radius2[self.mask].astype(np.int32),
                            weights=np.abs(self.zeta[self.mask])**2)
        self.shell_omega = 2*math.pi*ELL*np.sqrt(np.arange(len(self.shell_power)))

    def rms(self,u):
        q = self.shell_omega*u
        gain = 4*(np.sinc(q/math.pi)-np.cos(q))
        return float(np.sqrt(self.shell_power @ (gain*gain)))

    def reference(self,u):
        q = self.omega*u
        return np.fft.ifftn(4*(np.sinc(q/math.pi)-np.cos(q))*self.zeta,
                            norm='forward').real
