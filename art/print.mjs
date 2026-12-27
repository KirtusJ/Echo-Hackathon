import {g,start,size,logo,canvas,blue,gold,white,black,ink,dot,line,label,clean,fault,graph} from "./ink.mjs";
import {createCanvas} from '@napi-rs/canvas';
import {shell,fork,glyph,carrier} from "./sky.mjs";
import {atlas,sphere,threshold} from "./bench.mjs";
import {mkdirSync,writeFileSync} from "node:fs";
mkdirSync("../paper/plates",{recursive:true});
function save(name,x,y,w,h,fn){
 start();fn();let plate=createCanvas(w*size,h*size);
 plate.getContext('2d').drawImage(canvas,x*size,y*size,w*size,h*size,0,0,w*size,h*size);
 writeFileSync("../paper/plates/"+name+".png",plate.toBuffer("image/png"));
}
save("front",400,0,1120,1080,()=>shell(2.2,960,540,515));
save("clock",859,107,900,820,()=>carrier(3.6));
save("map",648,86,1160,879,()=>atlas(11,true));
save("sphere",899,121,820,825,()=>sphere(4,true));
save("tree",710,10,1060,1008,()=>fork(21,false,clean,true));
save("fork",705,8,1060,1008,()=>fork(15.3,false,clean,true));
save("back",400,0,1120,1080,()=>shell(8.9,960,540,502));
save("signs",0,0,1740,584,()=>{
 for(let j=0;j<2;j++){
   const a=j?fault:clean;
   for(let i=0;i<256;i++){
     glyph([37+875*j+25.5*(i%32),38+69*Math.floor(i/32),0],a.a[i],10,1,j&&i>=128);
   }
 }
});
save("one",0,0,1800,420,()=>logo(39,45,4.12,-.89));
save("scores",699,121,1120,800,()=>threshold(8.9,true));
