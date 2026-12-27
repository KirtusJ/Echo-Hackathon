"""Read-only consistency checks for a downloaded release. Uses the standard library.

Does not replay Lean, execute a shader, verify a signature, or decode H.264.
Trusted inputs are local. Use an independently pinned repository revision.
"""
from pathlib import Path
from math import isclose, pi, sin, cos, sqrt
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError('Run checks with assertions enabled')


def source(path):
    return (ROOT/path).read_text(encoding='utf-8')


def report(path):
    return json.loads(source(path))


def records(path):
    return list(map(json.loads,source(path).splitlines()))


def src_hash(p):
    return hashlib.sha256(source(p).encode()).hexdigest()


def sha(path):
    with (ROOT/path).open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def check_proofs():
    kernel=report('review/kernel.json')
    assert 'version 4.19.0' in kernel['version']
    assert kernel['modules']==13 and kernel['printed']==145
    expected={'First/'+p.stem for p in (ROOT/'First').glob('*.lean')}
    assert expected==set(kernel['rows'][-1]['imports'])
    seen=set()
    names=set()
    for item in kernel['rows']:
        path=item['module']+'.lean'
        assert src_hash(path)==item['sha256'],path
        assert item['module'] not in seen
        imports=[x.replace('.','/') for x in re.findall(r'^import (First\.\w+)',source(path),re.M)]
        assert imports==item['imports'] and seen.issuperset(imports)
        seen.add(item['module'])
        queries=re.findall(r'^#print axioms (\S+)',source(path),re.M)
        for name,closure in zip(queries,item['axioms'],strict=True):
            assert closure['name'].endswith('.'+name) or closure['name']==name
            assert closure['name'] not in names
            names.add(closure['name'])
            assert set(closure['uses'])<={'Classical.choice','propext','Quot.sound'}
    assert seen==expected|{'First'} and len(names)==kernel['printed']
    pairs=report('review/receiver.json')['receipt']
    assert len(pairs)==8 and len({p['id'] for p in pairs})==8
    for p in pairs:
        assert src_hash('claims/'+p['id']+'.spo1')==p['statement']
        assert src_hash('claims/'+p['id']+'.spe1')==p['evidence']
        prefix='REFUTED ' if p['id'].startswith('false-') else 'PROVED '
        assert p['verdict'].startswith(prefix) and p['mutant'].startswith('REJECTED ')
    print('Source receipts agree for Lean and Splendida.')


def check_times(rows):
    frame=0
    assert len(rows)==769
    assert len({r['grid'] for r in rows})==769
    for i,r in enumerate(rows):
        j=2*i
        angle=pi*j/3072
        u,v=sin(angle),cos(angle)
        t=u*u
        assert r['j']==j and r['frame']==frame
        assert r['repeat']==(120 if j==0 else 73 if j==1536 else 1)
        assert r['samples']==(0 if not j else 320 if j<=144 else 160)
        frame+=r['repeat']
        for key,x in (('u',u),('v',v),('t',t)):
            assert abs(x-r[key])<1.2e-13
        assert len(r['signed_probe_ppm'])==6
        assert all(r['minimum']<=d<=r['maximum'] for d in r['signed_probe_ppm'])
        assert all(re.fullmatch('[a-f0-9]{64}',r[k]) for k in ('grid','rgba'))
        if not j:
            assert r['mass_density_kg_m3'] is None and r['H_per_s'] is None
            assert r['maximum']==r['minimum']==r['rms_ppm']==0
            continue
        assert r['minimum']<0<r['maximum'] and r['rms_ppm']>0
        assert f"{r['t']:.7f}"==f'{t:.7f}'
        for key,x in [('mass_density_kg_m3',3/(32*pi*6.67430e-11*t*t)),
                      ('H_per_s',1/(2*t)),('length_km',960000*u),
                      ('sound_proper_km',2*299792.458*t/sqrt(3)),
                      ('sound_comoving_km',2*299792.458*u/sqrt(3))]:
            assert isclose(r[key],x,rel_tol=5e-12)
    assert frame==960
    # A close timestamp label alone would miss data moved between rows.
    trial=report('review/trajectory.json')
    assert [p['j'] for p in trial['rows']]==[r['j'] for r in rows[1:]]
    assert sum(p['signs'] for p in trial['rows'])==1606260637
    assert all(p['mismatches']==0 and 0<=p['relL2']<5e-5 for p in trial['rows'])
    assert trial['hash_matches']==769
    assert trial['step_sensitivity']['double']['max_rel']>5e-5
    print('Pilot, physical scales, exposure counts and archived comparison totals agree.')


def check_observations(rows,update):
    # The two step logs share ancestry. Use separate GPU and CPU computations.
    digest=hashlib.sha256()
    for row in rows:
        digest.update(bytes.fromhex(row['grid']))
    assert digest.hexdigest()==update['sha256_of_concatenated_binary_grid_digests'],'grid order'
    for row,b in zip(rows[1:],update['readings'],strict=True):
        assert row['j']==b['j'] and row['rms_ppm']==b['expected_rms_ppm'],'prediction'
        assert abs(b['measured_std_ppm']/row['rms_ppm']-1)<5e-5,'grid power'
    independent=report('review/probes.json')
    assert independent['units']=='ppm'
    assert independent['xyz']==[[59,68,52],[45,43,66],[76,55,54],
                                 [90,79,78],[108,46,15],[114,108,55]],'probe order'
    resolved=0
    for row,cpu in zip(rows,independent['rows'],strict=True):
        assert row['j']==cpu['j'] and abs(row['rms_ppm']-cpu['rms'])<1e-10,'CPU power'
        for x,y in zip(row['signed_probe_ppm'],cpu['probes'],strict=True):
            assert abs(x-y)<4e-5,'probe magnitude'
            if abs(y)>.01:
                assert x*y>0,'resolved sign'
                resolved+=1
    assert resolved==4600


def check_edition():
    base=report('proof/run.json')
    ed=report('proof/edition/run.json')
    comparison=report('review/edition.json')
    dec=report('review/vermilion.json')
    assert ed['base_sha256']==base['sha256']==comparison['accepted']
    assert base['hashes']==ed['hashes']
    assert ed['zeta']==base['zeta']==report('review/trajectory.json')['zeta_sha']
    assert ed['sha256']==dec['sha256']==comparison['vermilion']==sha('release/ECHO-III.mp4')
    assert ed['file_bytes']==(ROOT/'release/ECHO-III.mp4').stat().st_size
    assert ed['grid_matches']==comparison['records_equal_except_rgba']==769
    assert comparison['matched_bytes']==768*92*192*3
    for path,h in ed['hashes'].items():
        original='proof/baseline/' if path in ('device.py','typeplate.py') else 'src/'
        assert src_hash(original+path)==h,path
    update=report('review/binding.json')
    assert update['matches']==769 and update['worst_std_vs_rms']<5e-5
    for path,h in update['patched_sources'].items():
        assert src_hash('src/'+path)==h,path
    for path,h in ed['edition_sources'].items():
        assert src_hash(path)==h,path
    assert dec['frames']==960 and dec['clock_checks']==840 and dec['distinct_labels']==768
    assert 2*dec['clock_worst_error_pixels']<dec['stamp_distance_lower_bound']
    assert dec['max_RGB_MAE']<5
    labels=report('review/labels.json')
    assert labels['sha256']==ed['sha256'] and labels['timed_frames']==840
    assert set(labels['labels'])=={'proper_time','box','sound_horizon','rms'}
    assert all(2*r['worst']<r['min_hamming'] for r in labels['labels'].values())
    trial=report('review/isolation.json')
    assert trial['reproduced'] and trial['passed'] and trial['isolated_unchanged']
    assert trial['before']['device_sha256_lf']==ed['hashes']['device.py']
    assert trial['after']['device_sha256_lf']==update['patched_sha256']
    shell=report('proof/shell2.json')
    assert all(shell['checks'].values()) and len(shell['rows'])==10
    assert shell['metrics']['half_first_step_control_relative_L2']>.49
    new=records('proof/edition/steps.jsonl')
    check_times(new)
    check_observations(new,update)
    for x,y in zip(records('proof/steps.jsonl'),new,strict=True):
        assert x.pop('rgba')!=y.pop('rgba') and x==y
    files={}
    for row in source('release/SHA256SUMS').splitlines():
        h,path=row.split()
        assert path in ('ECHO-III.mp4','ECHO-III.pdf') and path not in files
        assert sha('release/'+path)==h
        files[path]=h
    assert len(files)==2
    print('Both files, ordered grid digest, 768 power checks and 4600 resolved probe signs agree.')


if __name__=='__main__':
    check_proofs()
    check_edition()
