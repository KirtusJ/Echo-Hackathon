import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import assert from 'node:assert/strict';

process.chdir(fileURLToPath(new URL('../',import.meta.url)));
function run(args,x=0){
  const r=spawnSync(process.execPath,['signals/run.mjs',...args],{encoding:'utf8'});
  assert.equal(r.status,x,r.stderr);
  return r.stdout.replaceAll('\r','');
}
for(const args of [[],['0'],['18'],['18','--fault']]){
  const receipt=JSON.parse(run(args));
  assert.equal(receipt.signedReturn,!args.includes('--fault'));
  assert.equal(receipt.terminalModes,2**Number(args[0]??8));
  console.log(receipt.depth,receipt.trial,receipt.root,receipt.rootDetail,receipt.humboldtRunMsIncludingStartup,'ms');
}
for(const fault of [false,true]){
  const trace=run(['8','--trace',...(fault?['--fault']:[])]);
  assert.equal(trace,readFileSync('art/data/'+(fault?'fault':'clean')+'.txt','utf8').replaceAll('\r',''));
}
for(const args of [['0','--fault'],['19'],['01'],['13','--trace'],['--other'],['8','8']])run(args,2);
console.log('Verified 2 traces and 6 invalid command-line inputs.');
