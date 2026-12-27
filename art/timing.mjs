// Validate presentation time independently of decoded frame order. Issue 7.
// A video packet is one access unit for these H.264 MP4 deliverables.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {statSync,lstatSync} from 'node:fs';
import {extname,resolve} from 'node:path';

export function guard(src, dest) {
  const a=statSync(src,{bigint:true});
  assert.ok(a.isFile(),'expected movie file');
  if(!dest)return;
  assert.equal(extname(dest).toLowerCase(),'.json','use a separate .json report');
  assert.notEqual(resolve(src),resolve(dest),'report aliases movie');
  const b=lstatSync(dest,{bigint:true,throwIfNoEntry:false});
  if(b){
    assert.ok(b.isFile()&&!b.isSymbolicLink(),'report must be a regular file');
    assert.ok(b.dev!==a.dev||b.ino!==a.ino,'report aliases movie');
    assert.equal(b.nlink,1n,'report has another hard link');
  }
}
export function checkGrid(rows,n,d) {
  assert.equal(rows.length,4290,'video packet count');
  assert.ok(n>0n&&d>0n);
  const packets=[...rows].sort(([a],[b])=>a<b?-1:a>b?1:0);
  for(const [i,[pts,duration]] of packets.entries()){
    assert.equal(pts*n*30n,BigInt(i)*d,'presentation time at frame '+i);
    assert.equal(duration*n*30n,d,'duration at frame '+i);
  }
  const [p,t]=packets.at(-1);
  assert.equal((p+t)*n,143n*d,'final presentation end');
  return {timeBase:n+'/'+d,packets:packets.length,grid:'i/30 s',duration:'1/30 s',endSeconds:143};
}
export function checkTiming(src,dest) {
  guard(src,dest);
  const child=spawnSync(process.env.FFMPEG||'ffmpeg',[
    '-hide_banner','-loglevel','error','-nostdin','-xerror','-copyts','-i',src,
    '-map','0:v:0','-c:v','copy','-f','framecrc','-'
  ],{encoding:'utf8',maxBuffer:8*1024*1024});
  if(child.error)throw child.error;
  assert.equal(child.status,0,child.stderr);
  const tb=child.stdout.match(/^#tb 0:\s*(\d+)\/(\d+)/m);
  assert.ok(tb,'missing packet time base');
  const rows=child.stdout.trim().split(/\r?\n/).filter(x=>!x.startsWith('#')).map(line=>{
    const fields=line.split(',').map(s=>s.trim());
    assert.equal(fields[0],'0');
    return [BigInt(fields[2]),BigInt(fields[3])];
  });
  return checkGrid(rows,BigInt(tb[1]),BigInt(tb[2]));
}
