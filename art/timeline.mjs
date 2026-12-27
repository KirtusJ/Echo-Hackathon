import {g,clamp,sweep,alpha,cos,sin,abs,PI,T,hypot,round,min,max,floor,mix,mono,blue,white,gold,black,
 line,pin,ring,dot,label,text,furniture,heading,clean,graph,body,ink} from "./ink.mjs";
import {glyph} from "./sky.mjs";
const stamp=n=>n.toString(2).padStart(8,"0");
// Exact scalar frame train. One slot is four consecutive signed samples.
// Each short stroke is a sample. The cursor freezes on three named frames.
export function train(t) {
 const u=min(255,round(127*sweep(t,.6,3.4)+sweep(t,4.6,4.81)+127*sweep(t,6.3,9.5)));
 furniture("03","TIME SLOTS","Each frame carries four samples. Its slot number encodes the path.","SYNCHRONIZED SWITCHES");
 heading(89,250,["One channel."],["A delay on each right arm spreads","the 256 histories through time."],72);
 label("SLOT   "+String(u).padStart(3,"0")+"  /  255",93,489,20,gold);
 text(stamp(u),88,613,91,white,{face:mono,spacing:3});
 label("BINARY ADDRESS",94,672,19,blue);
 text("Right turns    "+graph.fromZero[u],90,845,33,white,{face:mono});
 const [a,b]=clean.a[u];
 glyph([759,558,1],[a,b],67,1,true);
 for(let slot=0;slot<256;slot++){
  const [x,y]=clean.a[slot],j=slot%16,i=floor(slot/16),on=slot===u;
  const px=927+j*54,py=188+i*45.4;
  line(px-5,py,px+40,py,blue,.85,on?.85:.22);
  if(on){g.fillStyle=ink(gold,.2);g.fillRect(px-7,py-25,46,50)}
  for(let k=0;k<4;k++){
   const v=[x,y,-x,-y][k],col=on?gold:slot<u?white:blue;
   line(px+9*k,py,px+9*k,py-4.1*v,col,on?3.9:2.5,on?1:slot<u?.91:.47);
  }
 }
 alpha(sweep(t,4,4.58)*sweep(t,7.8,7),()=>{
   label("127 TO 128    /    ALL EIGHT BITS CHANGE",90,762,19,gold);
 });
 label("READ LEFT TO RIGHT, THEN DOWN",927,938,17,blue);
}
export function exactBench(t){
 furniture("06","FIXED GATES","A common table of four signs has a score of at most 2.","IDENTICAL PATH RECORDS");
 const turn=2*Math.acos(Math.sqrt(1/3)),base=turn/2;
 const S=(34+112*Math.SQRT2)/81;
 label("FOUR REFLECTIONS PER ROTATION",91,221,18,gold);
 heading(88,331,["A finite test."],["Mix the two address bits separately.","Combine four intensity correlations."],79);
 label("CHSH SCORE",93,629,20,blue);
 text(S.toFixed(4),84,773,135,white,{spacing:-4});
 text("Classical waves yield the same score.",92,864,30,blue,{face:body});
 const x=1324,y=524,r=316;
 ring(x,y,r,blue,1.25,.55);
 for(let j=0;j<72;j++){
   const a=j*T/72,v=j%6===0?18:7;
   line(x+(r+5)*cos(a),y+(r+5)*sin(a),x+(r+5+v)*cos(a),y+(r+5+v)*sin(a),blue,1,.6);
 }
 line(x-r-40,y,x+r+40,y,blue,1,.43);line(x,y-r-40,x,y+r+40,blue,1,.43);
 for(const s of [1,-1]){
   const col=s===1?gold:blue;
   for(let i=0;i<4;i++){
     const a=base*s*i,step=sweep(t,1+i*1.35,2.15+i*1.35),b=base*s*(i+step);
     if(step===0)continue;
     const rx=x+r*cos(b),ry=y-r*sin(b);
     g.beginPath();g.arc(x,y,r,-a,-b,s===1);g.strokeStyle=ink(col,.85);g.lineWidth=2.55;g.stroke();
     if(step<1||i===3){
       pin(rx,ry,8,col);
       line(x,y,rx,ry,col,2.5,.96);
     }else dot(rx,ry,5,col);
   }
 }
 dot(x+r,y,6,white);
 alpha(sweep(t,6.15,6.85),()=>label("OPPOSITE ROTATIONS",x,927,19,blue,"center"));
}
