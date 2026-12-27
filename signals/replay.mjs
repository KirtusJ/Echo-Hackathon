// Independent implementations. The only source of reference text is Lean.
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";
import { performance } from "node:perf_hooks";
import assert from "node:assert/strict";
process.chdir(fileURLToPath(new URL("../",import.meta.url)));
const hum=process.env.HUMBOLDT || "humboldt";
const can=process.env.CANARY || "canary";
const run=(exe,args,exit=0)=>{
  const r=spawnSync(exe,args,{encoding:"utf8",maxBuffer:1<<24});
  if (r.error) throw r.error;
  assert.equal(r.status,exit,r.stderr.slice(0,220));
  return (exit ? r.stderr : r.stdout).replaceAll("\r","");
};
const sha=s=>createHash("sha256").update(s).digest("hex");
const read=x=>readFileSync(x,"utf8").replaceAll("\r","");
const receipt={streams:[],headless:[],mutations:[],graph:{}};
const keep=(name,obj)=>writeFileSync(name, JSON.stringify(obj,null,2)+"\n");
mkdirSync("build",{recursive:true});
mkdirSync("art/data",{recursive:true});
run(hum,["make","signals/echo.txt","--output","build/echo.hb"]);
function signal(depth,flip,trace) {
  return run(hum,["run","build/echo.hb","="+depth,"="+flip,"="+trace]);
}
function exact(s,n,f) {
  const ref=read("build/oracle/"+n+"-"+f+".txt");
  if (s!==ref) {
    const a=s.split("\n"),b=ref.split("\n");
    const i=b.findIndex((v,i)=>v!==a[i]);
    throw Error("signed stream "+n+"-"+f+" line "+i+" expected "+b[i]+" saw "+a[i]);
  }
}
for (let n=0;n<=12;n++) for (let f=0;f<=Number(n>0);f++) {
  const s=signal(n,f,1);
  exact(s,n,f);
  const rows=s.trimEnd().split("\n").length-1;
  assert.equal(rows,5*2**n-3);
  receipt.streams.push({n,flip:f,rows,sha256:sha(s)});
  if(n===8) writeFileSync("art/data/"+(f?"fault":"clean")+".txt",s);
}
const clean=read("art/data/clean.txt"),fault=read("art/data/fault.txt");
const mutate=(label,expected,s)=>{
  assert.throws(()=>exact(s,8,expected),/signed stream/);
  receipt.mutations.push(label);
};
mutate("reflect one sample",0,clean.replace("O 1 1 -4 3","O 1 1 4 3"));
mutate("collapse all negative signs",0,clean.replaceAll("-",""));
mutate("swap two equal-power addresses",0,clean.replace("O 1 0 3 4\nO 1 1 -4 3","O 1 0 -4 3\nO 1 1 3 4"));
mutate("use the fault for the clean trajectory",0,fault);
mutate("discard the root detail",1,fault.replace(/D 0 0 .+\n/,"D 0 0 0 0\n"));
for (const args of [[0,1,0],[19,0,0],[13,0,1],[1,2,1],["1x",0,0]]) {
  assert.equal(signal(...args),"invalid\n");
}
for (let n=0;n<=18;n++) for(let f=0;f<=Number(n>0);f++) {
  const start=performance.now(), s=signal(n,f,0);
  const a=2**n*3,b=2**n*4;
  assert.equal(s,"END "+[n,f,f?0:a,f?0:b,f?a:0,f?b:0,0].join(" ")+"\n");
  if (n===18) console.log("headless",s.trim(),"wall ms including process",Math.round(performance.now()-start));
  receipt.headless.push(s.trim());
}

// Recover adjacency from dark-port output only. Each query starts with two
// phase-aligned copies of (3,4) and a compensated balanced recombination.
function distance(n,a,b) {
  let count=0;
  for(let bit=0;bit<n;bit++) {
    const signA=(a>>bit)&1?-1:1, signB=(b>>bit)&1?-1:1;
    const re=(3*signA-3*signB)/2, im=(4*signA-4*signB)/2;
    const dark=re**2+im**2;
    assert.ok(dark===0 || dark===25);
    count+=Number(dark>0);
  }
  return count;
}
const invoke=(args,exit=0)=>run(can,["call","std","canary_reach",JSON.stringify(args)],exit);
function reach(n,all) {
  const N=2**n, to=[],first=[0], scores=[];
  for(let i=0;i<N;i++){
    for(let j=0;j<N;j++) if (distance(n,i,j)===1) to.push(j);
    first.push(to.length);
  }
  assert.equal(to.length,N*n);
  for (let root=0; root<(all?N:1); root++) {
    const init=Array(N).fill(4294967295);
    init[root]=0;
    const out=JSON.parse(invoke([first,N,to,to.length,init,Array(N).fill(0)]));
    assert.equal(out.result,N);
    assert.equal(new Set(out.a5).size,N);
    assert.equal(out.a4.length,N);
    for (let j=0; j<N; j++) assert.equal(out.a4[j],distance(n,root,j));
    scores.push(out.a4);
  }
  receipt.graph[n]={vertices:N,arcs:to.length,origins:scores.length,comparisons:N*scores.length};
  if(n===8) keep("art/data/probes.json",{n,first,to,fromZero:scores[0]});
}
reach(6,true); reach(8,false);
// A buffer-length mismatch is a contract error. An invalid target is
// silently skipped by the library. These are different failure surfaces.
assert.match(invoke([[0,1,3],3,[1,0,2,1],4,[0,4294967295,4294967295],[0,0,0]],1),/contract/i);
const skipped=JSON.parse(invoke([[0,1,3,4],3,[4,0,2,1],4,[0,4294967295,4294967295],[0,0,0]]));
assert.equal(skipped.result,1);
receipt.canaryControls={shortBuffer:"rejected",outOfRangeTarget:"ignored"};
keep("review/replay.json",receipt);
console.log(receipt.streams.reduce((s,d)=>s+d.rows,0),"signed rows",receipt.streams.length,"streams",
            receipt.headless.length,"headless receipts",receipt.mutations.length,"mutants rejected");
console.log(receipt.graph,receipt.canaryControls);
