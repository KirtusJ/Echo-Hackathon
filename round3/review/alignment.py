"""Issue 9. Disturb only the phase of a conjugate pair in the active shader.
This 32³ stress fixture has no camera. Compare either side of |q|=1/4.
"""
import sys
import math
import json
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from device import Fluid, Initial, context
from film import module_hashes


def main():
    c=context()
    a=Initial(32,cut=13,rough=0)
    f=Fluid(c,a)
    mode=(0,0,1)
    w=float(a.omega[mode])
    z=a.zeta[mode]
    epsilon=.001
    results=[]
    def read():
        grid=f.read()
        val=np.fft.fftn(grid.astype('f8'),norm='forward')[mode]
        return grid,val/(4*z)
    for q in [.24,.26]:
        h=math.asin(q/w)/4
        f.reset()
        for _ in range(4):
            f.step(h)
        f.step(0.)
        # Save all rotors. Give both arms one identical extra zero-turn
        # dispatch, since even normalization at angle zero can affect rounding.
        state=f.rotations().copy()
        f.step(0.)
        base,clean=read()
        state[0,0,[1,-1]]*=np.exp(1j*epsilon)
        f.phase.write(state.tobytes())
        f.step(0.)
        mutated,response=read()
        p=complex(f.rotations()[mode])
        untwisted=p*np.exp(-1j*q)
        kernel=math.sin(q)/q-math.cos(q)
        pole=math.cos(q)/q+math.sin(q)
        theory=math.cos(epsilon)*kernel+math.sin(epsilon)*pole
        assert abs(untwisted-np.exp(1j*epsilon))<1e-6
        assert abs(clean-kernel)<2e-5
        assert abs(response-(kernel if q<.25 else theory))<2e-5
        assert (np.array_equal(base,mutated))==(q<.25),(q,abs(base-mutated).max(),clean,response)
        for _ in range(4):
            f.step(-h,emit=False)
        returned=complex(f.rotations()[mode])
        assert abs(returned-np.exp(1j*epsilon))<2e-6
        assert abs(returned-1)>.0009
        results.append(dict(q=q,clean=float(clean.real),changed=float(response.real),
            clean_over_q2=float(clean.real/q**2),baseline=kernel,perturbed_rotor_formula=theory,
            grid_identical=np.array_equal(base,mutated),imaginary_untwisted=float(untwisted.imag),
            real_untwisted_minus_one=float(untwisted.real-1),
            returned_distance_from_aligned=abs(returned-1)))
    assert c.error=='GL_NO_ERROR'
    result=dict(issue=9,renderer=c.info['GL_RENDERER'],side=32,epsilon=epsilon,
                shader=module_hashes()['modes.comp'],rows=results)
    (ROOT/'review/alignment.json').write_text(json.dumps(result,indent=2)+'\n')
    print(results)


if __name__=='__main__':
    main()
