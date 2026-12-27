// The independent .spo1 file is the receiver's statement.
// Expected verdicts are specified here, never inferred from evidence magic.
import {spawnSync} from "node:child_process";
import {readFileSync, writeFileSync, readdirSync, mkdirSync} from "node:fs";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
import {createHash} from "node:crypto";

process.chdir(fileURLToPath(new URL("../",import.meta.url)));
mkdirSync("build",{recursive:true});
const tool=process.env.SPLENDIDA || "splendida-order";
function run(args,exit,match){
  const out=spawnSync(tool,args,{encoding:"utf8"});
  if(out.error) throw out.error;
  const last=(out.stdout+out.stderr).trim().split(/\r?\n/).pop();
  assert.equal(out.status,exit,args.join(" ")+" "+last);
  assert.match(last,match);
  return last;
}
const negative=new Set(["bench/false-intrinsic","bench/false-whitening",
 "signal/false-collapsed","signal/false-equal-return","signal/false-erase",
 "signal/false-independent","signal/wrong-hand",
 "extension/false-exterior","extension/false-joint","audit/false-no-bypass","audit/false-same-phase"]);
const receipt=[];
const hash=b=>createHash("sha256").update(b).digest("hex");
for(const sector of ["signal","bench","extension","audit"]){
  const dir="claims/"+sector+"/", names=readdirSync(dir).sort();
  for(const name of names.filter(n=>n.endsWith(".spo1"))){
    const id=sector+"/"+name.slice(0,-5);
    const counter=negative.has(id);
    const claim=dir+name, evidence="claims/"+id+".spe1";
    const statement=readFileSync(claim), proof=readFileSync(evidence);
    const verdict=run(["check",claim,evidence],counter?2:0,counter?/^REFUTED /:/^PROVED /);
    // Bind the same evidence to a syntactically valid statement that
    // differs only in the domain. The receiver must notice the substitution.
    const txt=statement.toString();
    const alt=txt.replace(/^SPO1 (Z|R) /,(_,d)=>d==="Z"?"SPO1 R ":"SPO1 Z ");
    assert.notEqual(txt,alt);
    writeFileSync("build/change.spo1",alt);
    run(["check","build/change.spo1",evidence],1,/^REJECTED\s+Binding/);
    // Keep the original claim. Invalidate the scale or replace the
    // counterexample by a point that cannot refute it (checked individually for this set).
    const altered=counter?proof.toString().replace(/^at (.+)$/m,(_,v)=>"at "+v.split(" ").map(()=>id==="bench/false-whitening"?"1":"0").join(" "))
       :proof.toString().replace(/^scale .+$/m,"scale 0");
    assert.notEqual(altered,proof.toString());
    writeFileSync("build/change.spe1",altered);
    const reject=run(["check",claim,"build/change.spe1"],1,/^REJECTED /);
    receipt.push({id,statement:hash(statement),evidence:hash(proof),verdict,mutant:reject});
  }
}
assert.equal(receipt.length,60);
assert.equal(receipt.filter(x=>x.verdict.startsWith("REFUTED")).length,negative.size);
const limit=run(["solve","claims/limit/half.spo1"],3,/^INCONCLUSIVE /);
writeFileSync("review/receiver.json",JSON.stringify({receipt,limit},null,2)+"\n");
console.log(receipt.length-negative.size,"proved,",negative.size,"refuted,",
            receipt.length*2,"mutants rejected.",limit);
