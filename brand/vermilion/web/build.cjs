/* Run from the edition root. No server or CDN is needed for the output. */
const fs=require("node:fs"), sharp=require("sharp");
const read=p=>fs.readFileSync(p,"utf8");
(async()=>{
 const face=[["Bodoni","Bodoni"],["Bodoni","Italic"],["Inter","Inter"],["Plex","ibmplexmono"]];
 const css=face.map(([name,file])=>'@font-face{font-family:'+name+';font-weight:400;font-style:'+(file==='Italic'?'italic':'normal')+';src:url(data:font/ttf;base64,'+fs.readFileSync('fonts/'+file+'.ttf').toString('base64')+') format("truetype")}').join('\n');
 const licences=['Bodoni','Inter','ibmplexmono'].map(f=>read('fonts/'+f+'-OFL.txt')).join('\n\n');
 const pics=await Promise.all([0,1,2,3].map(async i=>'data:image/webp;base64,'+(await sharp('art/form-'+i+'.jpg').resize(1100).webp({quality:90}).toBuffer()).toString('base64')));
 const page=read('web/study.html')
   .replace('#CSS#',()=>css)
   .replace('#SEAL#',()=>read('identity/seal.svg'))
   .replace('#FIRST#',()=>pics[0])
   .replace('#PLATES#',()=>JSON.stringify(pics.slice(1)))
   .replace('#RENDERER#',()=>read('src/plate.js').replace('function plate(c){','function plate(c,smooth=true){').replace('antialias:true','antialias:smooth'))
   .replace('#LICENSES#',()=>licences);
 fs.writeFileSync('ECHO-Lab.html',page);
 console.log('ECHO-Lab.html',Buffer.byteLength(page),'bytes');
})().catch(e=>{console.error(e);process.exitCode=1})
