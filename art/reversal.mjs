// Full video decode plus a temporal alignment control on the projected model.
// Only the right-hand model field is included, excluding titles and labels.
import {spawn} from "node:child_process";
import {once} from "node:events";
import {createHash} from "node:crypto";
import {checkTiming,guard} from "./timing.mjs";
import {createReadStream,statSync, writeFileSync} from "node:fs";
import assert from "node:assert/strict";
const src=process.argv[2], dest=process.argv[3];
const snapshot=statSync(src,{bigint:true});
const timing=checkTiming(src,dest);
const hash=createHash("sha256");
for await(const buf of createReadStream(src)) hash.update(buf);
const sha256=hash.digest('hex');
const decoder=spawn(process.env.FFMPEG||"ffmpeg",[
 "-nostdin","-hide_banner","-v","error","-xerror","-threads","2","-i",src,
 "-map","0:v:0","-an","-filter_threads","1",
 "-vf","crop=2080:1744:1440:156,scale=260:218:flags=area,format=gray",
 "-fps_mode","passthrough","-pix_fmt","gray","-f","rawvideo","pipe:1"
],{stdio:["ignore","pipe","inherit"]});
const close=once(decoder,"close");
const size=260*218, hold=new Map(), scores=[], shifted=[];
let buffer=Buffer.alloc(0),frame=0;
function compare(x,y) {
 let delta=0;
 for(let j=0;j<size;j++) delta+=Math.abs(x[j]-y[j]);
 return delta/size;
}
for await(const chunk of decoder.stdout) {
 buffer=Buffer.concat([buffer,chunk]);
 let off=0;
 while(buffer.length-off>=size) {
   const f=buffer.subarray(off,off+size);
   if(frame>=16*30&&frame<38*30)hold.set(frame,Buffer.from(f));
   if(frame>=108*30+15&&frame<=130*30-15){
     const j=146*30-frame;
     scores.push(compare(f,hold.get(j)));
     // Keep the shift in the outward interval rather than wrapping across titles.
     shifted.push(compare(f,hold.get(j+(j<37*30?30:-30))));
   }
   off+=size;frame++;
 }
 buffer=buffer.subarray(off);
}
const [exit]=await close;
assert.equal(exit,0);assert.equal(frame,4290);assert.equal(buffer.length,0);
const mean=x=>x.reduce((sum,v)=>sum+v,0)/x.length;
const after=statSync(src,{bigint:true});
assert.ok(snapshot.size===after.size&&snapshot.mtimeNs===after.mtimeNs&&snapshot.ino===after.ino,"movie changed during check");
const report={sha256,timing,frames:frame,bytes:statSync(src).size,paired:scores.length,
 method:"Decode all frames, compare reversal pairs between 108.5s and 129.5s inclusive, outward time = 146s minus inward time. Crop 2080x1744 at (1440,156). Area downsample to 260x218 grayscale. Mean absolute error in 8-bit units.",
 alignedMean:mean(scores),alignedMax:Math.max(...scores),offsetOneSecondMean:mean(shifted),
 unit:"8-bit luma",shiftRule:"move reference one second later, or earlier when at or beyond 37s",
 scope:"This is an image comparison. Signed data and selected full-resolution marks receive separate exact and pixel-level checks."};
console.log(JSON.stringify(report));
assert.equal(scores.length,631);
assert.ok(report.alignedMean<report.offsetOneSecondMean);
guard(src,dest);
if(dest)writeFileSync(dest,JSON.stringify(report,null,2)+"\n");
