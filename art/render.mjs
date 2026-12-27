import {g,canvas,start,size,white,blue,gold,black,mono,body,sans,label,text,line,dot,ink,ring,
        PI,T,cos,sin,clamp,mix,alpha,sweep,haze,pin,clean,fault,graph,furniture,heading} from "./ink.mjs";
import {fork,title,shell,carrier,glyph} from "./sky.mjs";
import {train,exactBench} from "./timeline.mjs";
import {atlas,sphere,threshold,scar} from "./bench.mjs";
import {writeFileSync,readFileSync,mkdirSync,renameSync,existsSync} from "node:fs";
import {once} from "node:events";
import {spawn} from "node:child_process";
import {resolve} from "node:path";
import assert from "node:assert/strict";

function origin(t){
  const [[a,b]]=clean.r[0],scale=256;
  const residual=clean.d.flat().filter(([u,v])=>u!==0||v!==0);
  furniture("09","ORIGIN","At depth eight the buffered receiver starts its answer at sample 1021.","CLEAN RUN");
  heading(90,340,["Back at","the source."],["Both signed samples return.","Every auxiliary port is silent."],85);
  label("DECODED SAMPLES",92,699,19,blue);
  text("("+a/scale+", "+b/scale+")",85,805,79,white,{face:mono});
  label(String(255-residual.length)+" / 255  BLANKS",447,786,18,gold);
  const x=1235,y=513;
  for(let i=0;i<38;i++){
    const a=i/38;
    const r=131+a*258+18*sin(t*.69+4*a);
    const u=1.68*a-.22*t;
    ring(x,y,r,blue,1,(.61-.44*a)*(.65+.35*cos(t*.6+7*a)),u,u+T-.16-1.7*a);
  }
  glyph([x,y,0],[a,b],89,1,true);
}
// Timings are editorial seconds. Ticks are discrete.
const scenes=[
 [0,"Title",t=>title(t)],
 [6,"Carrier",carrier],
 [16,"Divergence",t=>fork(t)],
 [38,"Time slots",train],
 [49,"Probe distance",atlas],
 [61,"State sphere",sphere],
 [73,"Finite experiment",exactBench],
 [83,"Ideal comparison",threshold],
 [98,"Half-turn trial",scar],
 [108,"Clean inverse",t=>fork(22-t,true)],
 [130,"Origin",origin],
 [137,"Epilogue",t=>title(t,true)]
];
const seconds=143, fps=30, frames=seconds*fps;
// Pin the film to both the signs and the layer labels of its source.
function controls() {
 for (let k=0;k<=8;k++) {
   assert.equal(clean.o[k].length,2**k);
   const gain=2**(8-k);
   for(let i=0;i<2**k;i++) {
     let [a,b]=clean.o[k][i];
     assert.deepEqual(clean.r[k][i],[gain*a,gain*b]);
     if(k<8)assert.deepEqual(clean.d[k][i],[0,0]);
     assert.deepEqual(fault.o[k][i],[a,b]);
     let x=3,y=4;
     for(let b=0;b<k;b++)if((i>>b)&1)[x,y]=[-y,x];
     assert.equal(a,x);assert.equal(clean.o[k][i][1],y);
   }
 }
 for (let i=0;i<256;i++){
    const [a,b]=clean.a[i];
    assert.deepEqual(fault.a[i],i<128?[a,b]:[-a,-b]);
    assert.equal(graph.fromZero[i],i.toString(2).replaceAll('0','').length);
 }
 assert.deepEqual(fault.r[0][0],[0,0]);assert.deepEqual(fault.d[0][0],[768,1024]);
 assert.ok(fault.d.slice(1).flat().every(([u,v])=>u===0&&v===0));
}
function draw(T) {
  start();
  const i=scenes.findLastIndex(([t])=>t<=T);
  const [t,_,fn]=scenes[i],end=scenes[i+1]?.[0]??seconds;
  fn(T-t);
  const q=1-sweep(T,t,t+(i===0?.7:.32))*sweep(T,end,end-(i===scenes.length-1?1.1:.34));
  if(q>0){g.fillStyle=ink(black,q);g.fillRect(0,0,1920,1080)}
}
const mode=process.argv[2]||'stills';
const root=resolve(process.env.ECHO_DRIVE||"../build");
mkdirSync(root,{recursive:true});
controls();
if(mode==="stills"){
  const targets=process.argv.slice(3).map(Number);
  for(const t of targets.length?targets:[3,10,20.9,29,37,43,59,66,81,87.7,92,103,106,113,129,134,140]){
   draw(t);writeFileSync(root+"/scene-"+t+".png",canvas.toBuffer("image/png"));
  }
}else if(mode==="plates"){
  // High-resolution backdrops and vector projections for the print edition.
  const shots={
   front:()=>shell(2.8,960,540,500),
   map:()=>atlas(11,true),
   states:()=>sphere(4,true),
   weave:()=>fork(21,false,clean,true),
   fork:()=>fork(15,false,clean,true),
   view:()=>shell(7.2,960,540,515),
  };
  mkdirSync("../paper/plates",{recursive:true});
  for(const [name,f] of Object.entries(shots)){
    start(); f();
    writeFileSync("../paper/plates/"+name+".png",canvas.toBuffer("image/png"));
  }
}else if(mode==="film"||mode==="bench"){
  assert.equal(size,2);
  const full=mode==="film",N=full?frames:94;
  const out=root+(full?"/ECHO.part.mp4":"/probe.mp4");
  const meta=root+"/chapters.txt";
  writeFileSync(meta,";FFMETADATA1\n"+scenes.map(([t,title],i)=>"[CHAPTER]\nTIMEBASE=1/1000\nSTART="+t*1000+"\nEND="+(scenes[i+1]?.[0]??seconds)*1000+"\ntitle="+title+"\n").join(""));
  const options=["-hide_banner","-nostdin","-loglevel","error","-y","-f","rawvideo",
      "-pix_fmt","rgba","-s","3840x2160","-r",String(fps),"-i","pipe:0",
      ...(full?["-f","ffmetadata","-i",meta,"-map","0:v:0","-map_metadata","1","-map_chapters","1"]:[]),
      "-an","-vf","scale=out_color_matrix=bt709:out_range=tv,format=yuv420p",
      "-c:v","libx264","-preset","veryfast","-threads","5","-crf","14","-g","90",
      "-colorspace","bt709","-color_primaries","bt709","-color_trc","bt709",
      "-movflags","+faststart","-metadata","title=ECHO | One point, many histories",
      "-metadata","comment=Fictional ontology. A silent mathematical study.",out];
  const enc=spawn(process.env.FFMPEG||"ffmpeg",options,{stdio:["pipe","ignore","inherit"]});
  const exit=once(enc,"close");
  const begin=Date.now();
  for(let i=0;i<N;i++) {
    draw(full?i/fps:(i+.26)/N*seconds);
    if(!enc.stdin.write(canvas.data()))await once(enc.stdin,"drain");
    if((i+1)%120===0||i===N-1) {
      const sec=(Date.now()-begin)/1e3;
      const rpt={frames:i+1,of:N,wall:Math.round(sec),ms:Math.round(1000*sec/(i+1)),estimatedSecondsLeft:Math.round(sec*(N-i-1)/(i+1))};
      writeFileSync(root+"/progress.json",JSON.stringify(rpt));console.log(JSON.stringify(rpt));
    }
  }
  enc.stdin.end();
  const [code]=await exit;
  assert.equal(code,0,"encoder failed");
  if(full)renameSync(out,root+"/ECHO.mp4");
  console.log("elapsed",(Date.now()-begin)/1e3);
}else throw Error("Use stills, film, plates or bench.");
