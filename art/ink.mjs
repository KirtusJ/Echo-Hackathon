import {createCanvas,GlobalFonts} from "@napi-rs/canvas";
import {fileURLToPath} from "node:url";
import {readFileSync} from "node:fs";
process.chdir(fileURLToPath(new URL("./",import.meta.url)));
GlobalFonts.loadFontsFromDir("fonts");
export const W=1920,H=1080, PI=Math.PI,T=PI*2;
export const size=Number(process.env.ECHO_SCALE||2), canvas=createCanvas(W*size,H*size),g=canvas.getContext('2d');
export const white='#FFFFFF',blue='#9DD9FF',gold='#FFDE55',black='#000000';
export const mono='IBM Plex Mono',sans='Space Grotesk',body='Source Sans 3';
export const {sin,cos,abs,hypot,sqrt,pow,min,max,round,floor}=Math;
export const clamp=(x,l=0,h=1)=>min(h,max(l,x)),mix=(a,b,t)=>a+(b-a)*t,
 ease=x=>clamp(x)**2*(3-2*clamp(x)),sweep=(t,a,b)=>ease((t-a)/(b-a)),
 between=(t,a,b,fade=.65)=>sweep(t,a,a+fade)*sweep(t,b,b-fade);
export function alpha(q,f) {
 if(q<.001)return;
 g.save();g.globalAlpha*=min(1,q);f();g.restore();
}
export function ink(color,opacity=1) {
 return color+Math.round(clamp(opacity)*255).toString(16).padStart(2,'0');
}
export function text(s,x,y,pt,color=white,opt={}) {
 if(opt.a!==undefined&&opt.a<.001)return;
 g.fillStyle=opt.a===undefined?color:ink(color,opt.a);
 g.font=(opt.weight||400)+" "+pt+'px "' + (opt.face||sans)+'"';
 g.textAlign=opt.align||"left";
 if(opt.spacing)g.letterSpacing=opt.spacing+"px";
 g.fillText(s,x,y);
 if(opt.spacing)g.letterSpacing='0px';
}
export function label(s,x,y,pt=19,color=blue,align='left',spacing=1.5) {
 text(s,x,y,pt,color,{align,spacing,face:mono});
}
export function dot(x,y,r,col=white,q=1) {
 g.fillStyle=ink(col,q); g.beginPath(); g.arc(x,y,max(.01,r),0,T);g.fill();
}
export function line(x,y,u,v,col=white,w=1,a=1) {
 g.strokeStyle=ink(col,a); g.lineWidth=w;g.beginPath();g.moveTo(x,y);g.lineTo(u,v);g.stroke();
}
export function ring(x,y,r,col=white,w=1,a=1,from=0,to=T) {
 g.strokeStyle=ink(col,a);g.lineWidth=w;g.beginPath();g.arc(x,y,r,from,to);g.stroke();
}
export function path(points,col=blue,w=1,a=1) {
 g.strokeStyle=ink(col,a);g.lineWidth=w;g.beginPath();
 g.moveTo(points[0][0],points[0][1]);
 for(let k=1;k<points.length;k++)g.lineTo(points[k][0],points[k][1]);
 g.stroke();
}
export function curve(n,fn,col=blue,w=1,a=1,start=0,end=1) {
 g.strokeStyle=ink(col,a);g.lineWidth=w;g.beginPath();
 for(let k=0;k<=n;k++){
   const p=fn(mix(start,end,k/n));if(k)g.lineTo(p[0],p[1]);else g.moveTo(p[0],p[1])
 }g.stroke();
}
export function haze(x,y,r,col=blue,q=.25) {
 const a=g.createRadialGradient(x,y,0,x,y,r);
 a.addColorStop(0,ink(col,q));a.addColorStop(.18,ink(col,q*.53));a.addColorStop(.47,ink(col,q*.17));a.addColorStop(1,ink(col,0));
 g.fillStyle=a;g.fillRect(x-r,y-r,r*2,r*2);
}
export function pin(x,y,r=6,col=gold) {
 haze(x,y,r*10,col,.34);dot(x,y,r*1.1,col);dot(x,y,r*.52,white);
}
export function cross(x,y,r,col=white,op=.6) {
 line(x-r,y,x+r,y,col,1,op);line(x,y-r,x,y+r,col,1,op);
}
export function start() {
 g.resetTransform();g.globalAlpha=1;g.fillStyle=black;g.fillRect(0,0,W*size,H*size);
 g.scale(size,size);g.lineCap="round";g.lineJoin="round";g.textBaseline="alphabetic";
}
export function logo(x,y,s,angle=-.87,col=white) {
 // Hand-drawn monoline word mark. The clock hand is always outside the O.
 g.save();g.translate(x,y);g.scale(s,s);g.lineCap='butt';
 const w=12.5;
 for(const b of [0,44,88])line(0,b,b===44?60:72,b,col,w);
 ring(139,44,44,col,w,1,.65,T-.65);
 line(208,-6,208,94,col,w);line(278,-6,278,94,col,w);line(208,44,278,44,col,w);
 ring(353,44,44,col,w);
 dot(353+44*cos(angle),44+44*sin(angle),9.2,gold);
 g.restore();
}
export function furniture(num,name,foot,mark='ONE SPATIAL SITE') {
 logo(90,59,.295);line(237,55,237,90,blue,1,.45);
 label(num+'   /   '+name,267,80,20,white);
 label('FICTIONAL ONTOLOGY',1830,80,18,blue,'right');
 line(90,961,1830,961,blue,.9,.29);
 dot(98,1009,5.5,gold);label(foot,120,1016,19,white,'left',.9);
 label(mark,1830,1016,18,blue,'right',1.2);
}
export function heading(x,y,title,lines=[],s=83) {
 title.forEach((u,i)=>text(u,x,y+i*s*1.03,s,white,{weight:500,spacing:-2}));
 const pos=y+(title.length-1)*s*1.03+69;
 lines.forEach((u,i)=>text(u,x,pos+i*42,33,blue,{face:body}));
}
export function readTrial(name) {
 const o=Array.from({length:9},()=>[]),r=Array.from({length:9},()=>[]),d=Array.from({length:9},()=>[]),a=[];
 const doc=readFileSync('data/'+name+'.txt','utf8').trim().split(/\r?\n/);
 for(const row of doc.slice(0,-1)){
   const [tag,k,i,x,y]=row.split(' ');
   (tag==='A'?a:({O:o,R:r,D:d})[tag][+k])[+i]=[+x,+y];
 }
 r[8]=a;
 return {o,r,d,a};
}
export const clean=readTrial("clean"),fault=readTrial("fault");
export const graph=JSON.parse(readFileSync("data/probes.json","utf8"));
export const direction=p=>Math.atan2(p[1],p[0]);
