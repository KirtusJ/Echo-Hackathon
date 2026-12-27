// Sequential Lean replay. Run with lake env node review/recheck.mjs
// or first supply LEAN_PATH containing the pinned mathlib and its dependencies.
// Every local import comes from an initially empty build directory.
import {fileURLToPath} from "node:url";
import {resolve, delimiter, dirname, join} from "node:path";
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync,mkdtempSync,readdirSync,existsSync} from "node:fs";
import {spawnSync} from "node:child_process";
import assert from "node:assert/strict";
process.chdir(fileURLToPath(new URL("../",import.meta.url)));
mkdirSync("build",{recursive:true});
const root=mkdtempSync(resolve("build/kernel-")), lean=process.env.ECHO_LEAN||"lean";
mkdirSync(join(root,"Echo"));
const env={...process.env,LEAN_PATH:root+delimiter+(process.env.LEAN_PATH||"")};
function run(args) {
 const o=spawnSync(lean,args,{env,encoding:"utf8",maxBuffer:20*1024*1024});
 if(o.error)throw o.error;
 const log=(o.stdout+o.stderr).replaceAll("\r","");
 if(o.status!==0||/error:|warning:|sorryAx|[.]ofReduceBool/.test(log)) {
  console.error(log.slice(0,2700));throw Error("kernel replay failed for "+args.join(" "));
 }
 return log;
}
const version=run(["--version"]).trim();
assert.match(version,/version 4\.19\.0/);
const checked=new Map();
const code=f=>readFileSync(f,"utf8").replaceAll("\r","");
const hash=t=>createHash("sha256").update(t).digest("hex");
function check(module) {
  const src=module+".lean", text=code(src);
  if(checked.get(module)?.sha256===hash(text))return;
  const imports=[...text.matchAll(/^import (Echo\.[a-zA-Z]+)/gm)].map(a=>a[1].replaceAll(".","/"));
  for (const dep of imports) check(dep);
  const log=run(["-j2","-o",join(root,module+".olean"),src]);
  assert.equal(hash(code(src)),hash(text),src+" changed during check");
  const axioms=[...log.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)]
     .map(([,name,ax])=>({name,uses:ax?ax.split(",").map(x=>x.trim()):[]}));
  assert.equal(axioms.length,[...text.matchAll(/^#print axioms /gm)].length,src);
  for(const row of axioms) for (const a of row.uses)
    assert.ok(["propext","Quot.sound","Classical.choice"].includes(a),row.name+" uses "+a);
  checked.set(module,{module,sha256:hash(text),imports,axioms});
  console.log(checked.size,src,axioms.length);
  writeFileSync("build/kernel-progress.json",JSON.stringify([...checked.keys()]));
}
// The root must explicitly import every file. Include the foundational
// modules first and the late challenge modules last for readable logs.
const core=["Exact","History","Carrier","FiniteMenu","Coherence","Device","Kit","Control","Projection",
            "Dense","Dials","Closure","Distance","Optics","Bell","Records","Retune","Recorder","Boundary","FiniteTest","Link"];
for (const m of core) check("Echo/"+m);
const listed=()=>readdirSync("Echo").filter(f=>f.endsWith(".lean")).map(f=>"Echo/"+f.slice(0,-5)).sort();
for (const m of listed())check(m);
check("Echo");
assert.deepEqual([...checked.get("Echo").imports].sort(),listed());
for (const {module,sha256} of checked.values())assert.equal(sha256,hash(code(module+".lean")));
const rows=[...checked.values()];
const report={version,modules:rows.length-1,printed:rows.reduce((n,r)=>n+r.axioms.length,0),rows};
writeFileSync("review/kernel.json",JSON.stringify(report,null,2)+"\n");
console.log(report.modules,"modules,",report.printed,"printed axiom checks.");
console.log(run(["-j2","--run","signals/Oracle.lean"]).trim());
