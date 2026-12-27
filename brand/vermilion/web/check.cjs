const {chromium}=require('playwright'),sharp=require('sharp'),{pathToFileURL}=require('url'),assert=require('node:assert/strict');
(async()=>{
 const b=await chromium.launch({executablePath:process.env.CHROME,args:['--no-sandbox','--enable-unsafe-swiftshader','--enable-webgl']});
 const p=await b.newPage({viewport:{width:1440,height:900},acceptDownloads:true});
 const errors=[],external=[];
 p.on('pageerror',e=>errors.push(e.message));
 p.on('request',r=>{if(/^https?:/.test(r.url()))external.push(r.url())});
 p.on('console',m=>{if(m.type()==='error')errors.push(m.text().slice(0,150))});
 try{
 await p.goto(pathToFileURL('ECHO-Lab.html').href);
 await p.evaluate(async()=>await document.fonts.ready);
 console.log(await p.locator('#details').textContent());
 for(const [w,h] of [[1440,900],[1280,720],[393,852],[320,658],[820,1100],[944,680],[1024,768],[1600,1200],[1920,1080],[750,400]]){
  await p.setViewportSize({width:w,height:h});
  await p.evaluate(()=>new Promise(ok=>requestAnimationFrame(()=>requestAnimationFrame(()=>ok()))));
  const q=await p.evaluate(()=>{
   const el=k=>document.querySelector(k).getBoundingClientRect();
   return {w:document.documentElement.scrollWidth,h:document.documentElement.scrollHeight,main:Math.round(el('main').height),width:Math.round(el('canvas').width),height:Math.round(el('canvas').height),gap:Math.round(el('.control').top-el('canvas').bottom),space:Math.round(el('.control').top-el('.selector').bottom)};
  });console.log(w,h,q);assert.equal(q.w,w);assert(Math.abs(q.height-q.width)<2);
  await p.screenshot({path:'web/proof-'+w+'.jpg',quality:95,fullPage:true});
 }
 await p.setViewportSize({width:1280,height:720});
 for(let i=0;i<4;i++){
   const t=p.locator('.thumb').nth(i);await t.click();assert.equal(await t.getAttribute('aria-pressed'),'true');assert((await p.locator('#which').textContent()).includes('0'+(i+1)));
 }
 await p.locator('#play').click();assert.equal(await p.locator('#playtext').textContent(),'Pause');
 const start=Number(await p.locator('#scrub').inputValue());
 await p.waitForFunction(a=>Math.abs(a-Number(document.querySelector('#scrub').value))>=5,start);
 await p.locator('#play').click();assert.equal(await p.locator('#playtext').textContent(),'Play');
 await p.locator('#scrub').press('End');assert.equal(await p.locator('#angle').textContent(),'360°');
 await p.locator('#scrub').press('Home');assert.equal(await p.locator('#angle').textContent(),'000°');
 await p.locator('#notes').click();assert(await p.locator('#about').isVisible());
 for(const [idx,pair,sp,dp] of [[0,'(3, 4)','25','0'],[1,'(0, 0)','0','25'],[2,'(−3, −4)','25','0']]){
    await p.locator('#cases button').nth(idx).click();
    assert.equal(await p.locator('#pair0').textContent(),pair);
    assert.equal(await p.locator('#power0').textContent(),sp);
    assert.equal(await p.locator('#power1').textContent(),dp);
 }
 console.log('Three receiver cases passed');
 await p.screenshot({path:'web/notes.jpg',quality:94});
 await p.keyboard.press('Escape');assert(!(await p.locator('#about').isVisible()));
 await p.locator('#driver').click();await p.locator('#dismiss').click();
 console.log('All four plates, play/pause, cycle endpoints and notes passed');
 async function save(n){
 const dl=p.waitForEvent('download',{timeout:30000});
 await p.locator('#save').click();
 const f=await dl;const file=await f.path();
 const m=await sharp(file).metadata();assert.equal(m.width,n);assert.equal(m.height,n);
 const img=await sharp(file).resize(430).jpeg({quality:94}).toBuffer();
 const stats=await sharp(img).stats();assert(stats.channels[1].stdev>25);
 require('fs').writeFileSync('web/preview-'+n+'.jpg',img);
 console.log('Export passed',f.suggestedFilename(),m.format,m.width,m.height,'green channel SD',stats.channels[1].stdev.toFixed(2));
 }
 await save(4096);
 await p.addInitScript(()=>{const get=HTMLCanvasElement.prototype.getContext;HTMLCanvasElement.prototype.getContext=function(type,...args){return type==='webgl2'?null:get.call(this,type,...args)}});
 await p.reload();assert(await p.locator('#still').isVisible());assert(await p.locator('#play').isDisabled());
 await p.locator('.thumb').nth(2).click();await save(1100);
 assert.equal(errors.length,0,JSON.stringify(errors));assert.equal(external.length,0);
 console.log('Static fallback passed. No HTTP(S) requests or browser errors.');const q=await b.newPage({javaScriptEnabled:false});await q.goto(pathToFileURL('ECHO-Lab.html').href);assert(await q.locator('#still').isVisible());assert(await q.locator('#play').isHidden());console.log('No JavaScript fallback passed.');
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
