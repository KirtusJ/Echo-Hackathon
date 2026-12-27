const fs=require('node:fs'),path=require('node:path'),sharp=require('sharp'),{chromium}=require('playwright');
(async()=>{
const args=['--enable-webgl'];
if(process.env.SOFTWARE_GL==='1') args.push('--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader');
const b=await chromium.launch({executablePath:process.env.CHROME,args});
try{
const p=await b.newPage();await p.setContent('<canvas></canvas>');await p.addScriptTag({path:'src/plate.js'});
const info=await p.evaluate(()=>{window.c=document.querySelector('canvas');window.l=plate(c);return l.renderer});console.log(info);
if(process.env.REQUIRE_GPU==='1' && /swiftshader|llvmpipe|lavapipe|softpipe|software|unavailable|basic render/i.test(info))throw Error('Refusing a software or undisclosed graphics driver');
fs.mkdirSync('temp',{recursive:true});
fs.mkdirSync('art',{recursive:true});
const full=process.argv[2]==='full',size=full?2800:450;
let outputs=[];
for(let i=0;i<4;i++)for(let j=0;j<(full?1:3);j++){
 let t=full?[0,.333,.14,.71][i]:j/3;
 let data=await p.evaluate(([i,t,size])=>{c.width=c.height=size;l.draw(t,i);return c.toDataURL('image/png')},[i,t,size]);
 const f=Buffer.from(data.split(',')[1],'base64');
 if(full)await sharp(f).jpeg({quality:97,chromaSubsampling:'4:4:4'}).toFile('art/form-'+i+'.jpg');
 else outputs.push({input:f,top:i*size,left:j*size});
 console.log(i,t,f.length);
}
if(!full)await sharp({create:{width:size*3,height:size*4,channels:3,background:'#f6f3eb'}}).composite(outputs).resize(1350,1800).jpeg({quality:96}).toFile('temp/contact.jpg');
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
