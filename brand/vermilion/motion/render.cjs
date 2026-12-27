/*
 * ECHO | Overture
 * 1920 × 1080 silent H.264. Run "node render.cjs preview" to check the layout,
 * "node render.cjs" for the film and validation, or "node render.cjs qa" to
 * inspect the existing film. Set CHROME to your Chromium executable, and use
 * SOFTWARE_GL=1 to explicitly request the SwiftShader fallback.
 * REQUIRE_GPU=1 rejects a known software renderer or missing driver name.
 * The default shader target is 1968 pixels square, twice the final artwork size.
 * This is a decorative parametric surface. The phase is for animation only.
 * The conceptual subtitle names the topic of the fictional monograph.
 *
 * Needs Node 22+, playwright, FFmpeg with libx264, and FFprobe.
 * Frame times are fixed independently of the wall clock and device speed.
 */
'use strict';
const fs = require('node:fs');
const {once} = require('node:events');
const {spawn,execFileSync} = require('node:child_process');
const assert = require('node:assert/strict');
process.chdir(__dirname);
const width=1920, height=1080, rate=24, length=9, total=rate*length;
const movie=process.env.OUT||'ECHO-Overture.mp4', mode=process.argv[2]||'film';
const ff=process.env.FFMPEG||'ffmpeg', probe=process.env.FFPROBE||'ffprobe';
const ffbase=['-nostdin','-y','-hide_banner','-loglevel','error'];
const read=p=>fs.readFileSync(p,'utf8');
const family=f=>fs.readFileSync('../fonts/'+f+'.ttf').toString('base64');
const html='<!doctype html><meta charset=utf-8><style>body{margin:0;background:#f6f3eb}</style><canvas id="screen" width="1920" height="1080"></canvas>';
async function initialize({fonts,side}) {
  let raster = document.createElement('canvas');
  raster.width=raster.height=side;
  const plate = window.plate(raster);
  const screen=document.getElementById('screen');
  const c=screen.getContext('2d',{alpha:false,willReadFrequently:true});
  for (let [name,code] of Object.entries(fonts)) {
    const face=new FontFace(name,"url(data:font/ttf;base64,"+code+")");
    await face.load();document.fonts.add(face);
    if(face.status!=='loaded')throw new Error('Font failed: '+name);
  }
  await document.fonts.ready;
  const red='#B8341F',paper='#F6F3EB',black='#191817';
  const ease=(t,start,end)=>{let u=Math.max(0,Math.min(1,(t-start)/(end-start)));return u*u*(3-2*u)};
  const crop=(t,left,right)=>{let n=Math.max(0,Math.min(1,(t-left)/(right-left)));return 1-(1-n)**3};
  function text(content,family,size,spacing,x,y,color,opacity=1){
    c.globalAlpha=opacity;c.font=size+'px '+family;
    c.letterSpacing=spacing+'px';c.fontKerning='normal';
    c.textAlign='left';c.textBaseline='alphabetic';
    c.fillStyle=color;c.fillText(content,x,y);
    const metrics=c.measureText(content);
    return [content, x-metrics.actualBoundingBoxLeft,y-metrics.actualBoundingBoxAscent,
      x+metrics.actualBoundingBoxRight,y+metrics.actualBoundingBoxDescent];
  }
  // The final hold fixes one shader state and the entire typeset page.
  let previousPhase=-1;
  let leaf=document.createElement('canvas');leaf.width=leaf.height=side;
  let leafContext=leaf.getContext('2d',{alpha:false});
  window.renderAt=(index,meta)=>{
    const t=index/24, phase=ease(t,0,7.25);
    c.globalAlpha=1;c.fillStyle=paper;c.fillRect(0,0,1920,1080);
    if(phase!==previousPhase){
      plate.draw(phase,0);
      leafContext.drawImage(raster,0,0);
      previousPhase=phase;
    }
    c.imageSmoothingEnabled=true;c.imageSmoothingQuality='high';
    c.globalAlpha=ease(t,.18,2.85);
    c.drawImage(leaf,898,74,984,984);
    const boxes=[];
    // Use optical left edges for alignment.
    const head=ease(t,.0,1.72);
    boxes.push(text('ECHO','Bodoni',241,-10,117,549,black,head));
    const extend=crop(t,.15,2.7);
    c.globalAlpha=.96;c.fillStyle=red;c.fillRect(132,616,675*extend,2);
    boxes.push(text('A FICTIONAL ONTOLOGY','Inter',24,5.3,132,279,red,ease(t,.98,2.15)));
    boxes.push(text('The geometry of','Bodoni',67,-.85,130,738,black,ease(t,1.62,2.87)));
    boxes.push(text('a returning signal','Italic',67,-.85,130,819,black,ease(t,1.99,3.33)));
    c.globalAlpha=1;
    if(meta)return {boxes,renderer:plate.renderer,sampleFrame:index,shaderPhase:phase,shaderResolution:side};
    return screen.toDataURL('image/png').split(',')[1];
  };
  return window.renderAt(88,true);
}
async function make(){
  const {chromium} = require('playwright');
  const executablePath=process.env.CHROME;
  const args=['--no-sandbox','--disable-dev-shm-usage','--enable-webgl','--ignore-gpu-blocklist'];
  if(process.env.SOFTWARE_GL==='1')args.push('--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader');
  const browser=await chromium.launch({executablePath,args,headless:true});
  try{
    const page=await browser.newPage({viewport:{width,height}});
    const err=[];page.on('pageerror',e=>err.push(String(e)));
    page.on('console',m=>{if(m.type()==='error')console.error(m.text())});
    await page.setContent(html);
    await page.addScriptTag({content:read('../src/plate.js')});
    const fonts=Object.fromEntries(['Bodoni','Italic','Inter'].map(k=>[k,family(k)]));
    const meta=await page.evaluate(initialize,{fonts,side:Number(process.env.PLATE_WIDTH||1968)});
    console.log(meta);
    if(process.env.REQUIRE_GPU==='1') {
      assert(!/swiftshader|llvmpipe|lavapipe|softpipe|software|unavailable|basic render/i.test(meta.renderer),
             'Unknown or software driver detected. Check browser GPU access.');
    }
    for(let [,x,y,x2,y2]of meta.boxes)assert(x>70&&x2<900&&y>110&&y2<980);
    const frame=async i=>Buffer.from(await page.evaluate(n=>window.renderAt(n,false),i),'base64');
    if(mode==='preview'){
      fs.writeFileSync('ECHO-Overture.png',await frame(215));
      fs.writeFileSync('midpoint.png',await frame(87));
      return;
    }
    const encoder=spawn(ff,[...ffbase,'-f','image2pipe','-vcodec','png','-framerate',String(rate),'-i','pipe:0','-an',
      '-vf','scale=in_range=full:out_range=tv:out_color_matrix=bt709,format=yuv420p',
      '-c:v','libx264','-threads','3','-preset','veryfast','-crf','14','-g','48',
      '-colorspace','bt709','-color_primaries','bt709','-color_trc','bt709','-movflags','+faststart',movie],
      {stdio:['pipe','inherit','inherit']});
    let done=once(encoder,'close');const start=Date.now();let hold;
    try{
      for(let i=0;i<total;i++){
        const bytes=hold||await frame(i);
        if(i===174)hold=bytes;
        if(!encoder.stdin.write(bytes))await once(encoder.stdin,'drain');
        if(i%24===0)console.log(i,((Date.now()-start)/1000).toFixed(2)+' s elapsed');
      }
    }finally{encoder.stdin.end()}
    const [status]=await done;assert.equal(status,0);
    assert.equal(err.length,0,err.join('; '));
    fs.writeFileSync('ECHO-Overture.png',hold);
    fs.writeFileSync('provenance.json',JSON.stringify({...meta,chromium:browser.version()},null,2)+'\n');
  }finally{await browser.close()}
}
// Check coverage and timing on the decoded movie.
function qa(){
  const proc=(program,args)=>execFileSync(program,args,{maxBuffer:64*1024*1024});
  const decode=(...args)=>proc(ff,[...ffbase,'-i',movie,...args]);
  const meta=JSON.parse(proc(probe,['-v','error','-show_streams','-show_format',
    '-show_frames','-show_entries','stream=codec_name,width,height,avg_frame_rate,pix_fmt,color_space,nb_frames:format=duration:frame=pts_time','-of','json',movie]));
  assert.equal(meta.streams.length,1,'Only a single silent video stream is expected');
  const [v]=meta.streams;
  assert.equal(v.codec_name,'h264');
  assert.equal(v.width,width);assert.equal(v.height,height);
  assert.equal(v.avg_frame_rate,'24/1');assert.equal(Number(v.nb_frames),total);
  assert.equal(v.pix_fmt,'yuv420p');assert.equal(v.color_space,'bt709');
  assert.equal(Number(meta.format.duration),length);
  assert.equal(meta.frames.length,total);
  for(let i=0;i<total;i++)assert(Math.abs(Number(meta.frames[i].pts_time)-i/rate)<0.000001);
  const picks=[12,24,36,48,60,72,87,105,127,144,163,206];
  const select=picks.map(n=>'eq(n,'+n+')').join('+');
  decode('-vf',"select='"+select+"',scale=576:324:flags=area,tile=3x4:margin=5:padding=5:color=0x191817",
         '-frames:v','1','-q:v','2','-threads:v','1','frames.jpg');
  const w=480,h=270,n=w*h;
  const all=decode('-vf','scale=480:270:flags=area,format=gray','-f','rawvideo','pipe:1');
  assert.equal(all.length,n*total);
  function count(f,x0,y0,x1,y1,cutoff) {
    let hits=0;
    for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++)if(all[f*n+y*w+x]<cutoff)hits++;
    return hits;
  }
  const last=total-1;
  const ink={headline:count(last,29,90,193,141,160),descriptor:count(last,31,63,135,72,215),
             rule:count(last,32,152,202,156,220),title:count(last,29,170,164,190,170),subtitle:count(last,29,191,164,211,170)};
  for(let [name,n] of Object.entries(ink))assert(n>60,'Check '+name+' coverage');
  // Measure decoded variation in artwork only, after the type is fully revealed.
  const deltas=[];
  let left=w,top=h,right=0,bottom=0;
  for(let frame=1;frame<total;frame++){
    let delta=0;
    for(let y=0;y<h;y++)for(let x=222;x<w;x++){
      const offset=frame*n+y*w+x;
      delta+=Math.abs(all[offset]-all[offset-n]);
      if(all[offset]<219){
        left=Math.min(left,x);top=Math.min(top,y);
        right=Math.max(right,x);bottom=Math.max(bottom,y);
      }
    }
    deltas.push(delta/((w-222)*h));
  }
  const moving=deltas.slice(80,165),still=deltas.slice(174);
  const motion={meanChange:moving.reduce((a,b)=>a+b,0)/moving.length,
    minChange:Math.min(...moving),maxHoldChange:Math.max(...still)};
  assert(left>=227&&top>=21&&right<=467&&bottom<=262,'Check plate clearance');
  assert(motion.minChange>.03,'Unexpected frozen frame');
  assert(motion.maxHoldChange<.4,'Unexpected movement during hold');
  const rgb=decode('-ss','8','-frames:v','1','-threads:v','1','-f','rawvideo','-pix_fmt','rgb24','pipe:1');
  const paper=Array.from(rgb.subarray(0,3));
  assert(paper.every((v,i)=>Math.abs(v-[246,243,235][i])<=4));
  const {disposition,tags,...stream}=v;
  const report={stream,durationSeconds:length,presentationTimesVerified:total,
    contactSheetFrameNumbers:picks,samplingSize:[w,h],finalInkPixelCounts:ink,
    decodedPlateBounds:[left,top,right,bottom],motion,decodedPaperRGB:paper,
    sha256:require('node:crypto').createHash('sha256').update(fs.readFileSync(movie)).digest('hex')};
  fs.writeFileSync('qa.json',JSON.stringify(report,null,2)+'\n');
  console.log(report);
}
async function main(){
  assert(['preview','film','qa'].includes(mode));
  if(mode!=='qa')await make();
  if(mode!=='preview')qa();
}
main().catch(e=>{console.error(e);process.exitCode=1})
