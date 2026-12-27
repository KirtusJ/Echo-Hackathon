import {checkTiming,checkGrid,guard} from './timing.mjs';
import {mkdirSync,mkdtempSync,writeFileSync,linkSync,unlinkSync,rmdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
import assert from 'node:assert/strict';

const src=process.argv[2]||'release/ECHO.mp4';
const report=checkTiming(src);
assert.equal(report.timeBase,'1/15360');
const rows=Array.from({length:4290},(_,i)=>[BigInt(i)*512n,512n]);
const check=arr=>checkGrid(arr,1n,15360n);
check([...rows].reverse());
assert.throws(()=>check(rows.slice(1)),/packet count/);
assert.throws(()=>check(rows.with(200,rows[199])),/presentation time/);
assert.throws(()=>check(rows.with(4289,[rows[4289][0],513n])),/duration/);
assert.throws(()=>guard(src,src),/separate|aliases/);

mkdirSync('build',{recursive:true});
const tmp=mkdtempSync('build/time-');
const movie=join(tmp,'shifted.mp4'), sample=join(tmp,'input.mp4'), alias=join(tmp,'alias.json');
try {
  writeFileSync(sample,'dummy',{flag:'wx'});
  linkSync(sample,alias);
  assert.throws(()=>guard(sample,alias),/aliases|hard link/);
  const f=spawnSync(process.env.FFMPEG||'ffmpeg',[
    '-nostdin','-loglevel','error','-n','-i',src,'-map','0:v:0','-c','copy',
    '-bsf:v',String.raw`setts=pts=PTS+gte(DTS\,1658880)*15360:dts=DTS+gte(DTS\,1658880)*15360`,movie
  ],{encoding:'utf8'});
  assert.equal(f.status,0,f.stderr);
  assert.throws(()=>checkTiming(movie),/presentation time|duration/);
  console.log('PASS: grid including final duration, alias, duplicate, missing packet and 1s remux gap.');
} finally {
  for(const f of [alias,sample,movie])try{unlinkSync(f)}catch(e){if(e.code!=='ENOENT')throw e}
  rmdirSync(tmp);
}
