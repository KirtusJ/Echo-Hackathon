// Explicit identities in the Splendida Order polynomial language.
// Run only to re-author the paired files. check.mjs consumes separate files.
import {writeFileSync as write} from "node:fs";
import {fileURLToPath} from "node:url";
process.chdir(fileURLToPath(new URL("./",import.meta.url)));
function pair(name,vars,hyps,goal,at,...certificate){
  const lines=["SPO1 R "+vars,...hyps,"goal "+goal].join("\n")+"\n";
  write(name+".spo1",lines);
  write(name+".spe1",(certificate.length?"SPE1\n":"SPX1\n")+lines+
    ["at "+at,...certificate].join("\n")+"\n");
}
// p(x) = 45360 P_8(sqrt x). 0 <= x <= 1/16.
const p="x 15120 x 1512 x 54 x - * - * - *";
const domain=["ge x","ge 1 16 x * -"];
pair("launch-upper","x",domain,"ge 15120 x * "+p+" -","0",
 "scale 16","term 24138 0 0","term 54 0 0 1","term 16 0 0 0 0");
pair("launch-lower","x",domain,"ge 16 "+p+" * 240408 x * -","0",
 "scale 1","term 1512 0 1","term 863 0 0 0","term 1 0 0 0 1");
pair("false-global","x",["ge x"],"ge 16 "+p+" * 240408 x * -","1");
// Potential residual. y=psi, v=psi', a=psi''.
// F=q*a+4*v+q*y.  d=-2 q^2 y. q²*d'' + (q²−2)*d = -2*q³*F.
const F="q a * 4 v * + q y * +";
const DD="-4 y * 8 q * v * - 2 q * q * a * -";
const D="-2 q * q * y *";
const residual="q q * "+DD+" * q q * 2 - "+D+" * +";
pair("constraint","q y v a",["gt q","eq "+F],"eq "+residual,"1 1 0 -1",
 "scale 1","ideal 1 -2 q * q * q *");
pair("false-friction","q y v a",["gt q","eq "+F.replace("4 v","3 v")],
 "eq "+residual,"1 0 1 -3");
// For cs=cos step, sn=sin step, bank storage x=cos q, y=sin q.
const X="c x * s y * -",Y="s x * c y * +";
const sq=a=>a+" "+a+" *";
pair("norm","x y c s",["eq c c * s s * + 1 -"],
 "eq "+sq(X)+" "+sq(Y)+" + x x * y y * + -","1 0 0 1",
 "scale 1","ideal 0 x x * y y * +");
pair("signed-rotation","x y c s q",[],
 "eq "+Y+" q "+X+" * - c y q x * - * s x q y * + * + -",
 "0 1 1 0 1","scale 1");
// Equal norm cannot recover the signed readout.
pair("false-norm","x y u v q",["eq x x * y y * + 1 -","eq u u * v v * + 1 -","gt q"],
 "eq y q x * - v q u * - -","1 0 -1 0 1");
