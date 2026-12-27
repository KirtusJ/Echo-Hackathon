// A small CLI for the existing Humboldt runtime. No graphics or Lean runtime needed.
import {spawnSync} from 'node:child_process';
import {mkdirSync,mkdtempSync,unlinkSync,rmdirSync,existsSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join} from 'node:path';
import assert from 'node:assert/strict';

const argv=process.argv.slice(2);
const help='node signals/run.mjs [0..18] [--fault] [--trace]\n'+
    'Default: clean at depth 8. --fault negates the right subtree (positive depths only).\n'+
    '--trace emits signed numerator rows instead of a summary (up to depth 12).';
if(argv.length===1&&argv[0]==='--help'){console.log(help);process.exit(0)}
const fault=argv.includes('--fault'), trace=argv.includes('--trace');
const pos=argv.filter(x=>x!=='--fault'&&x!=='--trace');
const depth=pos[0]??'8',n=Number(depth);
if(pos.length>1||new Set(argv).size!==argv.length||!/^(?:0|[1-9]|1[0-8])$/.test(depth)
    ||(fault&&n===0)||(trace&&n>12)){
  console.error(help);process.exit(2);
}

const exe=process.env.HUMBOLDT||'humboldt';
const repo=fileURLToPath(new URL('../',import.meta.url));
function hum(...args){
  const r=spawnSync(exe,args,{cwd:repo,encoding:'utf8',maxBuffer:1<<24});
  if(r.error)throw Error('Set HUMBOLDT to the Humboldt executable or put it on PATH. '+r.error.message);
  if(r.status!==0)throw Error(r.stderr||'Humboldt returned '+r.status);
  return r.stdout.replaceAll('\r','');
}

mkdirSync(join(repo,'build'),{recursive:true});
const tmp=mkdtempSync(join(repo,'build','run-')), path=join(tmp,'echo.hb');
try{
  hum('make','signals/echo.txt','--output',path);
  const start=performance.now();
  const output=hum('run',path,'='+depth,'='+Number(fault),'='+Number(trace));
  const ms=performance.now()-start;
  const rows=output.trimEnd().split('\n'), k=2**n;
  // The final END receipt follows the 5k−3 signed data rows.
  assert.equal(rows.length,trace?5*k-2:1);
  const [tag,d,f,x,y,u,v,bad]=rows.at(-1).split(' ');
  assert.equal(tag,'END');
  assert.equal(d,depth);
  assert.equal(Number(f),Number(fault));
  const root=[Number(x)/k,Number(y)/k], detail=[Number(u)/k,Number(v)/k];
  assert.deepEqual(root, fault?[0,0]:[3,4]);
  assert.deepEqual(detail, fault?[3,4]:[0,0]);
  assert.equal(bad,'0');
  if(trace)process.stdout.write(output);
  else console.log(JSON.stringify({
    depth:n,terminalModes:k,forksEachWay:k-1,trial:fault?'right half negated':'clean',
    launch:[3,4],root,rootDetail:n?detail:null,otherNonzeroDetails:Number(bad),
    signedReturn:!fault,expectedResultConfirmed:true,
    humboldtRunMsIncludingStartup:Math.round(ms*10)/10
  },null,2));
} finally {
  for(const f of [path,join(tmp,'echo.hn')])if(existsSync(f))unlinkSync(f);
  rmdirSync(tmp);
}
