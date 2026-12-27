import {g,PI,T,clamp,abs,min,max,hypot,sqrt,cos,sin,floor,round,mix,sweep,ease,alpha,
 white,blue,gold,black,line,curve,haze,pin,dot,cross,ring,ink,label,text,mono,sans,body,
 logo,furniture,heading,clean,fault,graph,direction} from "./ink.mjs";
import {lens,wire,glyph} from "./sky.mjs";

const bands=Array.from({length:9},(_,d)=>graph.fromZero.flatMap((n,i)=>n===d?[i]:[]));
const sign=x=>(x<-.0005?"−":"+")+abs(x).toFixed(3);
export function atlas(t,plate=false){
 const map=lens(1240,516,408,10.02+t*.5), blend=sweep(t,3.3,7.7), wave=clamp((t-.4)*.8,-1,8.8);
 const pos=[];
 for(let d=0;d<=8;d++){
   const a=bands[d];
   for(let j=0;j<a.length;j++){
     const i=a[j], p=map(8,i), dx=695+132*d, dy=535+10.55*(j-(a.length-1)/2);
     pos[i]=[mix(p[0],dx,blend),mix(p[1],dy,blend),mix(p[2],.4,blend)];
   }
 }
 if(!plate){
  furniture("04","DISTANCE","Count which sign tests light the difference port.","EIGHT BIT TESTS");
  label("ALL TESTS AVAILABLE",90,249,18,gold);
  heading(87,348,["One bit","apart."],["An edge joins histories","with one mismatch."],86);
  alpha(sweep(t,4.4,6.4),()=>{
   line(90,671,523,671,blue,.9,.55);
   text("From 00000000",90,735,33,white,{face:mono});
   text("70 histories differ in four bits.",90,793,31,blue,{face:body});
  });
 }
 for(let i=0;i<256;i++){
   for(let k=graph.first[i]; k<graph.first[i+1];k++){
     const j=graph.to[k]; if(i>=j)continue;
     const d=min(graph.fromZero[i],graph.fromZero[j]),act=clamp(1-abs(wave-d-.5));
     wire(pos[i],pos[j],(.15+.14*sin(.7*i))*(1-blend),act>.6?gold:blue,.93,
       mix(.177,.09,blend)+act*.24);
   }
 }
 for(let d=0;d<=8;d++) {
   const active=clamp(1-abs(wave-d)),ac=d===4 && t>8.8;
   const col=ac||active>.68?gold:white;
   for(let i of bands[d]){
     const [x,y]=pos[i];
     if(d===0)pin(x,y,6,gold);
     else dot(x,y,clamp(3.3+1.25*active,3,5),col,.76+.24*active);
   }
   alpha(blend,()=>{
     label(String(d),695+132*d,937,22,blue,'center');
     label(String(bands[d].length),695+132*d,535-10.55*(bands[d].length-1)/2-25,22,d===4?gold:white,'center');
   });
 }
 if(!plate)alpha(blend,()=>label("MISMATCHES",651,937,16,blue,'right'));
}

// The sphere is drawn from a normalized explicit pair, not from an arbitrary movie path.
export function sphere(t,plate=false) {
 const X=1307,Y=531,R=327,cam=.73+.15*sin(t*.4),theta=.29;
 function project(x,y,z){
   const a=x*cos(cam)-y*sin(cam),b=x*sin(cam)+y*cos(cam);
   return [X+R*a,Y-R*(z*cos(theta)-b*sin(theta)), b*cos(theta)+z*sin(theta)]
 }
 const state=u=>{
   const polar=PI*(.45+.30*cos(u*.66+.8)),phase=.53*u-.6;
   const a=cos(.5*polar),b=0,c=sin(.5*polar)*cos(phase),d=sin(.5*polar)*sin(phase);
   return [2*(a*c+b*d),2*(a*d-b*c),a*a+b*b-c*c-d*d];
 };
 const v=state(t),label3=["X","Y","Z"];
 if(!plate) {
  furniture("05","TWO MODES","The three contrasts fix a unit state up to one common phase.","SEPARATE PREPARATION");
  label("NORMALIZED PAIR",92,231,20,gold);
  heading(88,339,["A sphere","of readings."],["Its points describe states.","The site is still a point."],82);
  for(let i=0;i<3;i++){
   const y=697+i*64;
   label(label3[i],92,y,23,blue);
   line(159,y-6,492,y-6,blue,1,.49);
   line(325,y-14,325,y+3,blue,1,.52);
   line(325,y-6,325+166*v[i],y-6,gold,3);
   dot(325+166*v[i],y-6,5,gold);
   label(sign(v[i]),526,y+3,23,white,'left',.1);
  }
 }
 haze(X,Y,R*1.15,blue,.082);
 ring(X,Y,R,blue,1.5,.72);
 const pp=(a,b)=>project(cos(a)*cos(b),cos(a)*sin(b),sin(a));
 for(let i=0;i<24;i++){
   const lon=T*i/24;
   curve(80,u=>pp((u-.5)*PI,lon),blue,1,.24);
 }
 for(let j=-11;j<=11;j++){
   const lat=j*PI/24,r=cos(lat);
   curve(145,u=>pp(lat,u*T),j===0?white:blue,j===0?1.55:.9,j===0?.68:.21);
 }
 for(let j=-31;j<32;j++){
   const lat=j*PI/64,n=round(152*cos(lat));
   for(let i=0;i<n;i++){
     const p=pp(lat,i*T/n+.026*t);
     if(p[2]>.03)dot(p[0],p[1],1.24,blue,.22+.35*p[2]);
   }
 }
 for(let i=0;i<3;i++){
   const a=[0,0,0];a[i]=1.16;
   let p=project(...a),q=project(...a.map(x=>-x));
   line(p[0],p[1],q[0],q[1],blue,1.25,.69);
   label(label3[i],p[0]+(i===2?0:15),p[1],21,white,'center');
 }
 for(let j=0;j<22;j++){
   const a=t-(22-j)*.155;
   curve(10,u=>project(...state(a+.155*u)),gold,3.25,.07+.92*j/21);
 }
 const point=project(...v);
 line(X,Y,point[0],point[1],white,2.5,.93);
 dot(X,Y,4,white);pin(point[0],point[1],9.5,gold);
 ring(point[0],point[1],19,gold,1.3,.93);
}
export function threshold(t,plate=false) {
 const x=d=>789+1950*d,y=s=>790-(s-.45)*249;
 const fixed=d=>(62-96*d)/25, peak=d=>2*sqrt(1+(1-2*d)**2);
 const d=.125*sweep(t,1.1,4.3)+.125*sweep(t,6.3,8.3)+.25*sweep(t,10.5,13.8);
 if(!plate){
  furniture("07","IDEAL COMPARISON","The fixed 4/5, 3/5 mixer is an ideal reference. Return loss is measured separately.","REAL UNIT RECORDS");
  label("TUNABLE MIXERS",91,232,19,gold);
  if(t<6.15){
    heading(88,336,["One eighth."],["At 12.5% loss, the reference","settings first admit a common","table of outcomes."],81);
  }else{
    heading(88,336,["Retune."],["Another angle beats the bound","until the records are orthogonal."],84);
    text("Classical waves do this too.",90,522,31,white,{face:body});
  }
  text((100*d).toFixed(1)+"%",86,738,100,white,{spacing:-2});
  label("POWER IN THE UNUSED PORT",93,803,19,blue);
 }
 for(let s of [1,1.5,2,2.5]){
   g.setLineDash(s===2?[10,9]:[]);
   line(x(0),y(s),x(.5),y(s),white,s===2?1.65:1,s===2?.78:.19);
   g.setLineDash([]);
   label(s.toFixed(1),x(0)-25,y(s)+7,19,s===2?white:blue,'right');
 }
 line(x(0),y(.5),x(0),y(3),blue,1,.45);
 line(x(0),y(.5),x(.5),y(.5),blue,1,.45);
 label("CHSH",x(0)-25,y(2.94)+3,20,white,"right");
 for(const v of [0,.125,.25,.375,.5]){
   line(x(v),y(.5),x(v),y(.5)+9,blue,1.25);
   label(String(v*100)+"%",x(v),y(.5)+44,19,v===.125?gold:blue,'center');
 }
 label("RETURN LOSS   D",x(.25),y(.5)+102,17,blue,"center");
 label("COMMON TABLE LIMIT",x(.5),y(2)+32,16,white,"right");
 curve(100,u=>[x(u/2),y(fixed(u/2))],blue,3.6);
 const show=plate?1:sweep(t,4.8,6.45);
 if(show)curve(128,u=>[x(u/2),y(peak(u/2))],gold,3.6,.99,0,show);
 g.setLineDash([5,8]);line(x(.125),y(.5),x(.125),y(2),blue,1.8,.82);g.setLineDash([]);
 line(x(d),y(.5),x(d),y(show?peak(d):fixed(d)),white,1.7,.66);
 pin(x(d),y(fixed(d)),6,blue);
 if(show>.95)pin(x(d),y(peak(d)),6,gold);
 label( "REFERENCE   "+fixed(d).toFixed(3),x(.5),183,21,blue,'right');
 alpha(show,()=>label( "SUPREMUM   "+peak(d).toFixed(3),x(.5),230,21,gold,'right'));
}

// Compare two complete acquisitions from the same source. Row needles at
// the apex are read directly from each stream. The last rows are numerical.
export function scar(t) {
 furniture("X","FAULT TRIAL","Every leaf keeps its power. One missed sign changes the return.","PAIRED RUNS");
 text("A hidden half-turn.",86,204,71,white,{spacing:-1.8});
 const on=sweep(t,2.4,4.2),end=sweep(t,5.3,6.2);
 for(let j=0;j<2;j++){
   const x=92+905*j, z=j?fault:clean, q=j?gold:blue;
   label(j?"RIGHT HALF FLIPPED":"CLEAN",x,293,21,q);
   line(x,320,x+811,320,q,1.22,.63);
   alpha(1-end,()=>{
     for(let i=0;i<256;i++){
       const a=x+14+25.24*(i%32), b=391+58*floor(i/32);
       let p=direction(clean.a[i]);
       const l=j&&i>=128?p+PI*on:p;
       let u=on===1?z.a[i]:[cos(l),sin(l)];
       glyph([a,b,0],u,9.2,1,j&&i>=128&&on>.1);
     }
     label("256 EQUAL POWERS",x,887,18,blue);
   });
   alpha(end,()=>{
      for(let i=0;i<2;i++){
        const p=(i?z.d:z.r)[0][0],x1=x+165+i*386;
        glyph([x1,549,0],p,101,1,!!p[0]);
        label(i?"ROOT DETAIL":"SOURCE",x1,731,19,blue,'center');
        text("("+p.map(v=>v/256).join(", ")+")",x1,805,45,white,{align:'center',face:mono});
      }
      label("OTHER 254 DIFFERENCES   /   ZERO",x,892,18,blue);
   });
 }
}
