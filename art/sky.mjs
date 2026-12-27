import {g,PI,T,W,H,clamp,abs,min,max,hypot,sqrt,cos,sin,floor,round,mix,sweep,ease,alpha,
 white,blue,gold,black,line,curve,haze,pin,dot,cross,ring,ink,label,text,mono,sans,body,
 logo,furniture,heading,clean,fault,graph,direction} from "./ink.mjs";

// A decorative frontispiece. One closed filament per terminal history.
// The position of its marker encodes the signed argument, not a spatial orbit.
export function shell(t,x0=1302,y0=532,radius=550,count=256,markers=true) {
 const view=.81+.17*sin(.26*t),cv=cos(view),sv=sin(view);
 const turn=-.65+.14*sin(.21*t),ct=cos(turn),st=sin(turn);
 const spin=-.15*t;
 haze(x0+radius*.09,y0-radius*.08,radius*1.1,blue,.052);
 const point=(a,b)=>{
   const l=a+b+.14*sin(3*a+.27*t)+.14*cos(b+.31*t);
   const r=.65+.295*cos(b+.4*sin(2*a+t*.24));
   const x=r*cos(l), y=r*sin(l), z=.353*sin(b)+.147*cos(3*l-.24*t);
   const v=y*cv+z*sv, h=z*cv-y*sv;
   const s=radius/(1-.14*h);
   return [x0+s*(x*ct-v*st),y0+s*(x*st+v*ct),h]
 };
 const pts=[];
 for(let i=0;i<count;i++){
   const a=i*T/count+spin, phase=direction(clean.a[i%256]), b=phase+.29*t;
   let p=point(a,b), warm=i%64===7 || i%64===8, c=warm?gold:blue;
   curve(180,u=>point(a,u*T),c,warm?1.6:.93,warm?.83:.124+.052*cos(4*a-t*.35));
   if(i%4===0) curve(32,u=>point(a,b+u*.96),i%32===0?gold:white,1.25,.53);
   pts.push([i,p]);
 }
 if(markers)for(let [i,[x,y,z]] of pts) {
  if(i%32===0)pin(x,y,3.6,gold);
  else dot(x,y,1.1+.64*(1+z),white,.36+.26*(1+z));
 }
}
export function title(t,closing=false) {
 const q=closing?1:0;
 shell(closing?6+(t*.38):t,1353,527,486);
 logo(100,346,1.54,-.94+t*.15);
 label("A FICTIONAL ONTOLOGY",105,243,21,blue,'left',3.6);
 if(!q){
   text("One point, many histories.",102,617,54,white,{spacing:-1.3});
   text("Can a signal make a world?",103,682,42,blue,{face:body});
 }else{
   text("The signal returns.",102,614,55,white,{spacing:-1.4});
   text("A detector click still needs a rule.",103,678,37,blue,{face:body});
 }
 line(104,836,172,836,gold,3);
 label(q?"ECHO   /   END OF THE CLEAN RUN":"ECHO   /   A STUDY IN REVERSAL",104,886,18,white);
 label("256   /   TERMINAL HISTORIES",1822,1019,16,blue,'right',1);
}
export function carrier(t) {
 const x=1311,y=521,r=319;
 const seed=clean.o[0][0];
 const pts=[seed];for(let j=1;j<4;j++)pts.push([-pts[j-1][1],pts[j-1][0]]);
 const clock=clamp((t-1)/1.9,0,4),k=floor(clock+.455)%4;
 const angle=direction(seed)+PI/2*(floor(clock)+sweep(clock%1,.22,.87));
 const pos=p=>[x+r*p[0]/5,y-r*p[1]/5];
 furniture("01","CARRIER","One backward tick sends (a, b) to (−b, a).");
 heading(90,321,["One site.","Four ticks."],["The trace changes sign","after two samples."],92);
 for(let j=0;j<4;j++){
   const w=pts[j],active=k===j;
   const a=98+163*j;
   line(a,677,a+122,677,active?gold:blue,active?3:1,active?1:.46);
   label('0'+j,a,719,20,active?gold:blue);
   text(w.map(x=>x<0?'−'+abs(x):x).join(', '),a,776,31,active?white:blue,{face:mono});
 }
 ring(x,y,r,blue,1,.48);
 for(let i=0;i<120;i++){
   const l=T*i/120, c=cos(l),s=sin(l),d=i%5===0?16:7;
   line(x+c*(r+7),y+s*(r+7),x+c*(r+d+7),y+s*(r+d+7),blue,i%5===0?1.5:.85,.53);
 }
 line(x-r-50,y,x+r+50,y,blue,1,.44);
 line(x,y-r-50,x,y+r+50,blue,1,.44);
 label("a",x+r+67,y+6,23,blue); label("b",x,y-r-60,23,blue,'center');
 for(let j=0;j<4;j++){
   const [a,b]=pos(pts[j]), [u,v]=pos(pts[(j+1)%4]);
   line(a,b,u,v,blue,1.5,.5);ring(a,b,7,white,1.8);
   label("0"+j,x+(a-x)*1.22,y+(b-y)*1.22+6,19,j===k?gold:blue,'center',.8);
 }
 for(let i=0;i<45;i++) {
  const p=i/45,theta=angle-.85*p;
  line(x,y,x+r*cos(theta),y-r*sin(theta),blue,1,.19*(1-p));
 }
 const [a,b]=[x+r*cos(angle),y-r*sin(angle)];
 line(x,y,a,b,white,2.5);pin(a,b,9);
 line(x,b,a,b,gold,1.35,.65);line(a,y,a,b,gold,1.35,.65);dot(x,y,5,white);
}

// A toroidal projection. Successive bits bisect alternate angular intervals.
// Only addresses, graph edges and clock directions carry model information.
export function lens(x0,y0,r0,t) {
 const beta=.81+.27*sin(t*.42),cv=cos(beta),sv=sin(beta),th=-.38+.29*cos(t*.41);
 const ct=cos(th),st=sin(th),spin=t*.32;
 return function place(k,i) {
   if(!k)return [x0,y0,.32];
   let u=0,v=0,p=.5,q=.5;
   for(let b=0;b<k;b++) {
    let bit=(i>>(k-1-b))&1;
    if(b%2===0){u+=p*bit;p*=.5}else {v+=q*bit;q*=.5}
   }
   if(k===1) {const side=i===0?-1:1;return [x0+side*r0*.63,y0-side*r0*.29*sin(.6*t),i*.3]}
   const a=(u+p)*T+spin, b=(v+q)*T+.55*spin+.32*sin(3*a+.24*t), radius=.66+.32*cos(b);
   const x=radius*cos(a),y=radius*sin(a),z=.36*sin(b)+.112*cos(3*a-t*.18);
   const h=y*cv+z*sv,d=z*cv-y*sv, r=r0/(1-.18*d);
   return [x0+r*(x*ct-h*st),y0+r*(x*st+h*ct),d];
 };
}
export function wire(p,q,turn,col,w,a,frac=1) {
 if(a<.002||frac<.001)return;
 const dx=q[0]-p[0],dy=q[1]-p[1];
 const midx=(p[0]+q[0])/2-turn*dy,midy=(p[1]+q[1])/2+turn*dx;
 const x1=mix(p[0],midx,frac),y1=mix(p[1],midy,frac);
 const x=mix(x1,mix(midx,q[0],frac),frac),y=mix(y1,mix(midy,q[1],frac),frac);
 g.strokeStyle=ink(col,a);g.lineWidth=w;g.beginPath();g.moveTo(p[0],p[1]);g.quadraticCurveTo(x1,y1,x,y);g.stroke();
 return [x,y,mix(p[2],q[2],frac)];
}
export function glyph(p,z,r,op=1,accent=false) {
 const [x,y,h]=p,col=accent?gold:blue;
 if(!z[0]&&!z[1]){ring(x,y,r*.67,white,1.4,op*.55);return}
 const a=direction(z),c=cos(a),s=sin(a);
 if(r>19) {
  haze(x,y,r*2.5,blue,.105*op);
  line(x-r*1.18,y,x+r*1.18,y,blue,1.1,.26*op);
  line(x,y-r*1.18,x,y+r*1.18,blue,1.1,.26*op);
 }
 dot(x,y,r,black,.9*op);ring(x,y,r,col,r>14?1.8:1.1,op*.81);
 line(x,y,x+r*c,y-r*s,white,min(3,max(r*.14,1.55)),op);
 dot(x+r*c,y-r*s,clamp(.22*r,1.6,6),gold,op);
}
const schedule=[1,6.6,9.95,12.64,14.77,16.47,17.91,19.17,20.45];
function frame(t) {
 let k=schedule.filter(v=>t>=v).length-1;
 if(k<0)return [0,0];
 if(k===8)return [8,0];
 return [k,sweep(t,mix(schedule[k],schedule[k+1],.18),mix(schedule[k],schedule[k+1],.94))];
}
export function fork(t,back=false,trial=clean,plate=false) {
 // A discrete layer is drawn with its actual signed values. The trajectory
 // between layers is an editorial interpolation in the display plane.
 const [k,f]=frame(t),map=lens(1235,513,407,1+t*.41),data=back?trial.r:trial.o;
 const radius=[89,63,48,35,28,20,14,10,7.5];
 const state=f>.46?k+1:k;
 const q=state===0?0:2**state;
 const live=state===0?1:q;
 if(!plate) {
   furniture(back?"08":"02",back?"RETURN":"DIVERGENCE",
    back?"Undo the tick. Keep the sum and every difference.":"Split into equal amplitudes. Turn the right arm one tick.",
    "CLOCK HANDS SHOW PHASE");
   label(back?"INWARD    /    CLEAN RUN":"OUTWARD    /    CLEAN RUN",92,255,19,gold);
   text(back?"Gather.":"Divide.",86,369,98,white,{spacing:-2.5});
   text(String(live).padStart(3,'0'),86,603,154,white,{spacing:-5});
   label((live===1?"MODE":"MODES")+" AT DEPTH "+String(state).padStart(2,"0"),94,658,21,blue);
   for(let i=0;i<=8;i++){
     const x=101+i*49;
     if(i<8)line(x,785,x+49,785,blue,1,i<state?.85:.26);
     if(i===state)dot(x,785,7,gold);
     else if(i<state)dot(x,785,3.7,blue);else ring(x,785,3.7,blue,1,.7);
   }
   label(back?"08   TO   00":"00   TO   08",92,848,21,white);
 }
 if(k===0&&f<1){
   for(let j=0;j<5;j++)ring(1235,513,147+j*57+sin(.52*t)*23,blue,1,(1-f)*(.23-j*.03),-.12*t+j*.8,4.92-.12*t+j*.8);
 }
 for(let l=1;l<=k;l++){
   for(let i=0;i<2**l;i++){
     const p=map(l-1,i>>1),q=map(l,i);
     const bend=(i%2)?-.52:.52, power=clamp(.71-.042*(k-l),.11,.62)*(.8+.31*q[2]);
     wire(p,q,bend,blue,l<5?1.8:1.28,power);
     if(l<=5){
       for(let j=1;j<max(5,34-5*l);j++)wire(p,q,bend*(1+.017*j),blue,.95,.35*power);
     }
   }
 }
 if(k>=5) {
   // Secondary filaments follow measured cube edges. At lower levels the
   // same spoke connects prefixes with the remaining address bits zero.
   let view=Array.from({length:2**k},(_,i)=>map(k,i));
   const z=clamp((k-5+f)/2);
   for(let i=0;i<view.length;i++) {
     const a=i<<(8-k);
     for(let l=graph.first[a];l<graph.first[a+1];l++){
       const b=graph.to[l]>>(8-k);if(b<=i)continue;
       wire(view[i],view[b],.155+.15*sin(i*.8),blue,1,z*.185*(1-f));
     }
   }
 }
 const draw=[];
 for(let i=0;i<2**k;i++){
   const p=map(k,i);
   if(f<.65)draw.push([p,data[k][i],radius[k],1-sweep(f,.08,.65),i===0]);
   if(f>.001){
     for(let arm=0;arm<2;arm++){
       let j=2*i+arm,q=map(k+1,j);
       const tip=wire(p,q,arm?-.52:.52,white,2.2-.14*k,.85-(.37*f),f);
       if(!tip)continue;
       if(k<=5)for(let j=1;j<max(6,35-5*k);j++){
         wire(p,q,(arm?-.52:.52)*(1+.017*j),j%8===0?white:blue,1.12,.18,f);
       }
       if(k<=4)haze(tip[0],tip[1],148-k*19,blue,.18);
       let op=sweep(f,.04,.43);
       if(op>0) draw.push([tip,data[k+1][j],mix(radius[k]*.35,radius[k+1],f),op,j===0]);
     }
   }
 }
 draw.sort((a,b)=>a[0][2]-b[0][2]);
 for(let v of draw)glyph(...v);
}
