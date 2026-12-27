const {chromium}=require('playwright'),path=require('node:path'),fs=require('node:fs'),url=require('node:url');
const {documentOf,head,foot,fig,paper,ink,red}=require('./book.cjs');
const add=`
h2{font-size:63px;margin-top:38px}
.sub{font:14px/1.4 M;letter-spacing:.035em;text-transform:uppercase}
.g{display:grid;grid-template-columns:1fr 1fr;gap:25px}
img{display:block}
.desc{font-size:18.5px;line-height:1.42;letter-spacing:-.022em}
.col{height:108px;padding:17px;display:flex;flex-direction:column;justify-content:space-between;font:14px M;letter-spacing:.02em}
.case{padding:16px 0 17px;border-top:1px solid;display:grid;grid-template-columns:208px 1fr;gap:18px;align-items:start}
.case a{font:26px/1.12 B;letter-spacing:-.04em;text-decoration:none}
.case a span{font-size:15px;font-family:S}
.case p{font-size:17.75px;line-height:1.39}
`
const one=`<section style="padding:44px 49px">
<header><div class="id"><img alt="" src="identity/seal.svg">ECHO</div><div>Identity review &nbsp; / &nbsp; 02</div></header>
<h1 style="font-size:91px;margin:39px 0 21px;line-height:1">A question<br><em>in vermilion</em></h1>
<p style="width:447px;font-size:20px;position:relative;z-index:2">How do you give a fictional theory a visual identity without making the artwork look like experimental evidence?</p>
<img src="art/form-3.jpg" style="width:913px;position:absolute;right:-219px;bottom:-311px" alt="Enlarged detail of the vermilion surface">
<div style="position:absolute;bottom:60px;left:49px;max-width:179px">
<div class="sub red" style="line-height:1.5">Adversarial<br>claim review</div>
<div style="width:100px;border-top:1px solid;margin:18px 0"></div>
<div class="sub">27 December 2026</div></div></section>`;
const two=`<section>${head(2,'The first edition')}
<h2>Keep the <em>quarter-turn</em></h2>
<p>My first cover gave the eye a gold point to follow. That worked beautifully in motion. The point also had a job to do. It marked the actual direction of the starting pair.</p>
<div class="g" style="margin:30px 0 21px">
<div><img src="checks/baseline/cover.png" width="332" alt="Original dark cover with glowing blue wires and gold point"><div class="sub" style="margin-top:11px">01 &nbsp; Original cover</div></div>
<div><img src="checks/baseline/comparison.png" width="332" alt="Page six. Two similar blue webs have different output labels"><div class="sub" style="margin-top:11px">02 &nbsp; Original page 6</div></div></div>
<div class="scope"><h3>The caption did the work.</h3>
<p class="desc">Both webs contain the same four bright destinations. A reader has to trace fine lines back to individual slots to see which assignments changed. The labels tell us which port wins, but the webs show the inputs.</p></div>
<div class="scope"><h3>Give the result its own figure.</h3>
<p class="desc">The new diagram separates the two contributions, draws their directions and prints the signed outputs. Removing colour still leaves the bar position, length and numbers. The complete input gets its own page.</p></div>
${foot(2,'Decision  /  Separate artwork and evidence')}</section>`;
const three=`<section>${head(3,'The signature')}
<h2>Four cuts,  <em>one turn</em></h2>
<p>The seal repeats one curved blade at 90° intervals. It recalls the four ticks of the model. The open centre lets the paper run through the mark.</p>
<div style="margin:23px 0 31px;border-bottom:1px solid;padding:48px 0 51px"><img alt="Vermilion seal beside the ECHO wordmark" width="664" style="margin:auto" src="identity/signature.svg"></div>
<div class="g"><div><div class="sub red">First use</div><p class="cap" style="margin-top:12px">Pair the seal with the name. Give the lockup clear space equal to a quarter of the capital height. Use the standalone seal on a later page or in a tab.</p></div>
<div><div class="sub red">Where it can fail</div><p class="cap" style="margin-top:12px">The seal can read as an aperture. The letterforms carry the name. Keep them large enough to retain the hairlines, and use the silhouette alone at icon size.</p></div></div>
<div style="display:flex;height:158px;margin:32px 0 13px">
${[['#191817','seal-white'],['#B8341F','seal-white'],['#e5dfd1','seal-ink'],['#331512','seal-white']].map(([bg,file])=>`<div style="background:${bg};width:25%;display:grid;place-content:center"><img width="96" src="identity/${file}.svg" alt="Seal variant"></div>`).join('')}</div>
<div class="sub" style="display:grid;grid-template-columns:repeat(4,1fr);text-align:center"><span>Ink</span><span>Vermilion</span><span>Warm grey</span><span>Oxblood</span></div>
${foot(3,'Vector masters  /  Identity')}</section>`;
const four=`<section>${head(4,'Type and colour')}
<h2>Where the eye <em>lands</em></h2>
<p>Reserve the largest type for the name and the question. Let the apparatus explain itself in ordinary sentences. Keep the coordinates, labels and signs close to the diagram they describe.</p>
<div class="scope" style="margin-top:32px"><div class="sub red">Bodoni Moda &nbsp; / &nbsp; Display</div><h3 style="font-size:57px;margin:14px 0 21px">What counts as <em>return?</em></h3></div>
<div class="scope"><div class="sub red">Inter &nbsp; / &nbsp; Text and figures</div><p style="font-size:23px;margin:11px 0 18px">A turn changes the pair and preserves its length.</p></div>
<div class="scope"><div class="sub red">IBM Plex Mono &nbsp; / &nbsp; Coordinates and file paths</div><div style="font:21px M;margin:13px 0 27px;letter-spacing:0">(3, 4) &nbsp; → &nbsp; (−4, 3) &nbsp; &nbsp; &nbsp; &nbsp; Echo/Exact.lean</div></div>
<div style="display:grid;grid-template-columns:repeat(4,1fr);margin-bottom:22px">${[['Ink','#191817'],['Vermilion','#B8341F'],['Oxblood','#331512'],['Paper','#F6F3EB']].map(([name,code],i)=>`<div class="col" style="background:${code};color:${i===3?ink:paper};${i===3?'border:1px solid':''}"><span>${name}</span><span>${code}</span></div>`).join('')}</div>
<p class="cap">Ink on paper measures 15.99 to 1. Vermilion on paper measures 5.34 to 1. These ratios apply to flat colour. Keep type away from shaded folds. Preserve case in filenames so a reader can copy them.</p>
${foot(4,'Type specimens  /  Screen colours in sRGB')}</section>`;
const five=`<section>${head(5,'External grounding')}
<h2>How physicists <em>explain</em></h2>
<p style="margin-bottom:28px">Four editorial choices shaped this edition. Each source below links to the example that informed it. The palette and type are my own design choices.</p>
${[
['Perimeter<br>Institute','https://perimeterinstitute.ca/research/research-areas/quantum-gravity','The quantum gravity overview introduces a problem before surveying approaches. The ECHO cover asks when a signal has returned. The reader gets a concrete case before the apparatus.'],
['CERN','https://home.cern/science/physics/standard-model/','The Standard Model overview identifies both its reach and its omissions. The reader closes with what ECHO must assume, including an order of readings and a receiver.'],
['Einstein Online','https://www.einstein-online.info/en/spotlight/gw_waves/','The gravitational wave explainer explicitly flags exaggerated stretching. Here the plate caption explains that a drawing rule produces the folds. They carry no measurements.'],
['AAS Journals','https://journals.aas.org/graphics-guide/','The graphics guide addresses colour accessibility and figure reproduction. The white space, arrows and signed values in the mixer figure keep the comparison legible in grayscale.']
].map(([name,url,body])=>`<div class="case"><a href="${url}">${name} <span>↗</span></a><p>${body}</p></div>`).join('')}
<p class="cap" style="border-top:1px solid;padding-top:15px">These are presentation precedents. They imply no endorsement of ECHO or evidence for its physical claims.</p>
${foot(5,'Sources  /  Linked examples')}</section>`;
const six=`<section>${head(6,'Verdict')}
<h2>Keep the <em>signed pair</em></h2>
<p>Bars alone would still fail one test. They distinguish the two ports, but they lose a reversal of every sign. The finished figure prints both coordinates. Page 5 of the reader tests this failure.</p>
<img style="width:688px;margin:29px 0" alt="Full final mixer diagram. A half-turn changes the active output." src="figures/ports.svg">
<div class="g"><div><div class="sub red">Verified in this edition</div><p class="cap" style="margin:10px 0 0">Two computations agreed on the outputs. The checker caught all 1,794 altered inputs and six damaged diagrams. The test counts describe deliberately chosen cases.</p></div>
<div><div class="sub red">Still open</div><p class="cap" style="margin:10px 0 0">Show the old and new figures without captions in randomized order. Ask which port receives the pair, then ask whether a full sign reversal changes its power.</p></div></div>
<div class="scope"><p class="cap">I would publish the reader as an exploration. Whether readers recognize the seal or understand the result faster remains a question for an audience test.</p></div>
${foot(6,'ACR  /  Exploratory design decision')}</section>`;
const pages=[one,two,three,four,five,six];
async function run(){
 const b=await chromium.launch({executablePath:process.env.CHROME,args:['--no-sandbox']});
 try{
 const p=await b.newPage({viewport:{width:800,height:1000},deviceScaleFactor:2});
 async function open(body,ex=''){
 const f='temp/guide.html';
 fs.writeFileSync(f,documentOf(body,add+ex).replace('<title>ECHO — A study of return','<title>ECHO — A question in vermilion | Identity review'));
 await p.goto(url.pathToFileURL(path.resolve(f)).href);
 await p.evaluate(async()=>{await document.fonts.ready;await Promise.all([...document.images].map(i=>i.decode()))});
 }
 await open(pages.join(''));
 console.log(await p.evaluate(()=>[...document.querySelectorAll('section')].map(s=>[...s.children].map(i=>[i.tagName,Math.round(i.getBoundingClientRect().bottom-s.getBoundingClientRect().top)]))));
 await p.pdf({path:'ECHO-Design.pdf',printBackground:true,preferCSSPageSize:true,tagged:true,outline:true});
 const social=`<section style="width:1280px;height:640px;padding:54px 67px"><div style="position:relative;z-index:2"><div style="display:flex;align-items:center;gap:19px" class="m"><img width="43" src="identity/seal.svg"><div style="font-size:20px;letter-spacing:.05em">A fictional ontology</div></div>
<h1 style="font:205px/1 B;letter-spacing:-.055em;margin:37px 0 37px -7px">ECHO</h1><div style="width:482px;height:1px;background:#191817;margin-bottom:32px"></div>
<h3 style="font-size:58px;letter-spacing:-.05em">When has a signal<br><em>really</em> returned?</h3></div>
<img src="art/form-0.jpg" style="width:665px;position:absolute;top:9px;right:12px"></section>`;
 await p.setViewportSize({width:1280,height:640});
 await open(social);
 await p.screenshot({path:'print/ECHO-Preview.png',scale:'css'});
 await p.screenshot({path:'print/ECHO-Banner.png'});
 }finally{await b.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1});

