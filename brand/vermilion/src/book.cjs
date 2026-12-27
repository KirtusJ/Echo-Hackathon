const {chromium}=require('playwright'),path=require('node:path'),fs=require('node:fs'),url=require('node:url');
fs.mkdirSync('temp',{recursive:true});
const base=url.pathToFileURL(process.cwd()+'/');
const paper='#F6F3EB', ink='#191817', red='#B8341F';
const css=`
@font-face{font-family:B;src:url(fonts/Bodoni.ttf)}
@font-face{font-family:I;src:url(fonts/Italic.ttf)}
@font-face{font-family:S;src:url(fonts/Inter.ttf)}
@font-face{font-family:S;src:url(fonts/Bold.ttf);font-weight:700}
@font-face{font-family:M;src:url(fonts/ibmplexmono.ttf)}
@page{size:800px 1000px;margin:0}
*{box-sizing:border-box}
body{margin:0;color:${ink};background:${paper};font:20px/1.45 S;letter-spacing:-.024em;-webkit-print-color-adjust:exact;print-color-adjust:exact;font-synthesis:none;font-variant-numeric:tabular-nums}
section{break-after:page;position:relative;overflow:hidden;width:800px;height:1000px;padding:42px 56px 46px}
section:last-child{break-after:auto}
h1,h2,h3,p{margin:0;font-weight:400}
h1,h2,h3{font-family:B;letter-spacing:-.055em;line-height:1.04}
h2{font-size:69px;margin:44px 0 25px}
h3{font-size:39px;margin:0 0 10px}
em{font-family:I;font-style:normal}
.m,header,footer{font:14px/1.32 M;letter-spacing:.052em;text-transform:uppercase}
header,footer,.row{display:flex;justify-content:space-between;align-items:center}
header{border-bottom:1.25px solid;padding-bottom:15px}
header .id{display:flex;gap:12px;align-items:center}
header img{width:26px}
footer{position:absolute;bottom:36px;left:56px;right:56px;border-top:1px solid;padding-top:14px;font-size:13px}
.red{color:${red}}
p{max-width:670px;text-wrap:pretty}
.cap{font-size:16.8px;line-height:1.42;letter-spacing:-.018em}
.lead{font:32px/1.19 B;letter-spacing:-.033em}
.num{color:${red};margin:0 0 8px}
.dark{background:#331512;color:${paper}}
.dark .red,.dark .num{color:#FFAD88}
.cover{padding:36px 48px}
.cover header{border:0;padding:0;font-size:15px}
.cover header img{width:34px}
.cover h1{font-size:248px;line-height:1;letter-spacing:-.045em;text-align:center;position:relative;top:-3px;margin:0 -25px;z-index:1}
.cover .art{width:630px;position:absolute;left:85px;top:291px}
.cover .deck{position:absolute;bottom:49px;left:48px;right:48px;border-top:1.3px solid;padding-top:17px;font:41px/1.06 B;letter-spacing:-.052em;text-align:center}
.mark{font:14px M;letter-spacing:.12em}
a{color:inherit;text-decoration-thickness:1px;text-underline-offset:3px}
.equation{font:35px/1.35 B;letter-spacing:-.02em;margin:20px 0}
.scope{width:100%;border-top:1.5px solid;padding-top:15px;margin-top:24px}
svg{overflow:visible;display:block}
small{font:13px M;letter-spacing:.035em}
`
const head=(i,name,dark=false)=>`<header><div class="id"><img alt="" src="identity/seal${dark?'-white':''}.svg">ECHO</div><div>${name}</div></header>`;
const foot=(n,label)=>`<footer><span>${label}</span><span>0${n} / 06</span></footer>`;
const fig=(n,label)=>`<div class="m num">Fig. 0${n} &nbsp; ${label}</div>`;
const pairs=[[3,4],[-4,3],[-3,-4],[4,-3],[3,4]];
function dial(a,b,x,y,size,color,ring=true){
 const d=size/5;
 return `<g transform="translate(${x} ${y})">${ring?`<circle r="${size}" fill="none" stroke="#91897c" stroke-width="1.1"/><path d="M-${size} 0H${size}M0 -${size}V${size}" fill="none" stroke="#c8c1b5" stroke-width="1"/>`:''}<line x1="0" y1="0" x2="${a*d}" y2="${-b*d}" stroke="${color}" stroke-width="${ring?3.6:2.1}" stroke-linecap="round"/><circle r="${ring?6:3.3}" cx="${a*d}" cy="${-b*d}" fill="${color}"/><circle r="${ring?3.3:1.3}" fill="${ink}"/></g>`;
}
let sequence=`<svg width="688" height="190" role="img" aria-label="Five signed states in order, closing after four backward ticks.">`;
pairs.forEach(([a,b],j)=>{let x=60+j*142;
sequence+=dial(a,b,x,71,49,j%4===0?red:ink)+`<text text-anchor="middle" x="${x}" y="157" font-family="S" font-size="19">(${a}, ${b})</text><text text-anchor="middle" x="${x}" y="185" font-family="M" fill="${j%4===0?red:ink}" font-size="14">${['START','TICK 1','TICK 2','TICK 3','RETURN'][j]}</text>`.replaceAll('(-','(−').replaceAll(', -',', −')});
sequence+='</svg>';
let grid=`<svg width="430" height="438" role="img" aria-label="The 256 clean arrivals read in row order. A dot gives the direction of each signed pair.">`;
let csv='slot,a_times_16,b_times_16\n';
for(let j=0;j<256;j++){
 let n=j.toString(2).replaceAll('0','').length,[a,b]=pairs[n%4];
 csv+=j+','+a+','+b+'\n';
 let x=14+j%16*26.6,y=14+Math.floor(j/16)*26.6+(j>=128?10:0);
 grid+=dial(a,b,x,y,10.5,j>=128?red:ink,false);
}
grid+=`<path d="M0 218H426" stroke="${ink}" stroke-width="1.1"/></svg>`;
fs.writeFileSync('figures/arrivals.csv',csv);
fs.writeFileSync('figures/directions.svg',grid.replace('<svg ', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 430 438" '));
const cover=`<section class="cover"><header><span>A fictional ontology</span><img src="identity/seal.svg" alt=""><span>A study of return</span></header><h1>ECHO</h1><img class="art" alt="Illustration of a twisting vermilion ring" src="art/form-0.jpg"><div class="deck">When has a signal really returned?</div></section>`;
const one=`<section>${head(2,'The starting point')}
<h2>A clock at <em>one point</em></h2>
<p>A signal comes back with all its power. Has it returned to its starting state? To make that question precise, ECHO begins with one spatial point and two consecutive readings at that point.</p>
<div class="equation" style="text-align:center;margin:24px 0 21px">J (a, b) &nbsp;=&nbsp; (−b, a)</div>
<p>Call the readings <em style="font-size:25px">a</em> and <em style="font-size:25px">b</em>. The rule reverses each reading after two ticks. Moving one tick backward therefore gives the pair (−b, a). On paper, this looks like a quarter-turn.</p>
<div style="margin:23px 0 26px">${sequence}</div>
${fig(1,'Four backward ticks')}
<p class="cap">The first reading runs horizontally, the second vertically. Each dot has squared distance 25 from the centre. Only the fourth tick restores both readings.</p>
<div class="scope"><p class="cap"><b>What the circle means.</b> The axes compare readings at two times. They give the single point no extra physical directions.</p></div>
${foot(2,'One point  /  Two readings')}</section>`;
const two=`<section>${head(3,'The apparatus')}
<h2>One signal,  <em>256 arrivals</em></h2>
<p>Write (3, 4) as the complex number <span style="white-space:nowrap">3 + 4i</span>. At each split, a blank second input lets the apparatus send the signal down two branches. The right copy takes a quarter-turn. Both shrink by a factor of √2.</p>
<div style="display:flex;gap:28px;margin:38px 0 27px;align-items:flex-start">
<div style="flex:none">${grid}</div>
<div style="margin-top:1px">
${fig(2,'Clean train')}
<p class="cap">Read across each row from the top left. The dot gives the direction. All 256 pairs have the same length, 5/16.</p>
<p class="m" style="margin:24px 0 8px">Slots 0–127</p>
<p class="cap">The first split sent these arrivals to the left.</p>
<p class="m red" style="margin:38px 0 8px">Slots 128–255</p>
<p class="cap">The right branch fills the lower half. In the next test, every dot below the line turns halfway around.</p>
</div></div>
<div class="scope"><p class="cap"><b>Where the power goes.</b> Define power as the sum of the squared lengths. Eight splits along each path give 2⁸ arrivals. Each carries 25/256, so the total is still 25. The grid records slot order. Its rows and columns have no spatial meaning.</p></div>
${foot(3,'Eight layers  /  Balanced splits')}</section>`;
const three=`<section>${head(4,'The receiver')}
<h2>The <em>wrong</em> port</h2>
<p>Run the tree in reverse. Each mixer undoes the right branch’s quarter-turn and divides both the sum and the difference by √2. The sum goes toward the source. The difference goes to a detail port.</p>
<img style="display:block;width:688px;margin:38px 0 24px" alt="Power shifts from source to root detail when the second half is reversed." src="figures/ports.svg">
${fig(3,'The last mixer')}
<p class="cap">L and R include the final normalization. On the clean run each contributes half of p. Negating slots 128–255 reverses R, so the two contributions cancel at the source and reinforce at the root detail. Each bar shows squared length. All other 254 detail ports carry zero in both runs.</p>
<div class="scope"><p class="lead">The receiver gets all 25 units back.<br>Only the first run puts them at the source.</p></div>
${foot(4,'Two runs  /  Equal power')}</section>`;
const four=`<section class="dark">${head(5,'A stronger test',true)}
<h2 style="font-size:74px">What if we check<br><em class="red">every</em> power meter?</h2>
<p>There is a harder case. Negate all 256 arrivals. The receiver is linear, so every output changes sign. Any output that was zero stays zero. Every power meter gives exactly the same reading as before.</p>
<div style="margin:44px 0 32px;border-top:1px solid;border-bottom:1px solid;padding:20px 0 23px">
<div class="row m"><span style="width:33%">Run</span><span style="width:36%">Source pair</span><span>Source power</span></div>
${[['Clean','(3, 4)'],['All signs flipped','(−3, −4)']].map(([k,v])=>`<div class="row" style="margin-top:21px"><span style="width:33%">${k}</span><span class="red" style="font:43px B;letter-spacing:-.036em;width:36%">${v}</span><span style="font:43px B;text-align:right;width:17%">25</span></div>`).join('')}
</div>
<p class="cap">In both runs the 255 detail powers are zero. A reference that fixes the sign distinguishes these two source pairs. A reader given only the powers cannot do so.</p>
<div style="margin-top:38px" class="num m">Criterion for this experiment</div>
<p class="lead" style="font-size:35px">Recover the original signed pair at the source and leave every detail port empty.</p>
${foot(5,'A counterexample  /  Global sign')}</section>`;
const five=`<section>${head(6,'Interpretation')}
<h2>What comes <em>before</em><br>the receiver?</h2>
<p>ECHO gives us a sharp test for return once we supply a clock, a branching rule and a receiver. The harder question is why anything at a single point would retain a sequence of readings or favour this comparison over another.</p>
<div style="display:flex;align-items:center;gap:22px;margin:18px 0 13px">
<img src="art/form-2.jpg" style="width:361px;margin-left:-14px" alt="Decorative form in vermilion ink">
<div><div class="m num">Plate II &nbsp; / &nbsp; Four folds</div>
<p class="cap">The engraved loop is an illustration of recurrence. Its twists come from a drawing rule. No measured wave or physical surface enters the calculation.</p>
<p class="cap" style="margin-top:18px">The model assumes an ordered pair. This experiment cannot explain how independent records or spatial geometry first arise.</p></div></div>
<div class="scope"><p class="cap"><b>Model and calculation.</b> Adapted from Kirtus Justus’s <a href="https://github.com/KirtusJ/Echo-Hackathon/tree/50ee6d9ba82a83df9e08894820fd476537bc87b6">ECHO</a>, revision 50ee6d9b. See <a href="https://github.com/KirtusJ/Echo-Hackathon/blob/50ee6d9ba82a83df9e08894820fd476537bc87b6/Echo/Exact.lean">Echo/Exact.lean</a> for the discrete construction. The case on page 5 follows from linearity. This fictional ontology makes no empirical claim here.</p></div>
${foot(6,'ECHO  /  A study of return')}</section>`;
const sections=[cover,one,two,three,four,five];
const title='ECHO — A study of return';
function documentOf(body,extra=''){return `<!doctype html><html lang="en"><head><meta charset="utf-8"><title>${title}</title><base href="${base}"><style>${css}${extra}</style></head><body>${body}</body></html>`}
async function make(){
 const b=await chromium.launch({executablePath:process.env.CHROME,args:['--no-sandbox']});
 try{
 let p=await b.newPage({viewport:{width:800,height:1000},deviceScaleFactor:2});
 async function load(html){
 fs.writeFileSync('temp/book.html',html);
 await p.goto(url.pathToFileURL(path.resolve('temp/book.html')).href);
 await p.evaluate(async()=>{await document.fonts.ready;await Promise.all([...document.images].map(i=>i.decode()))});
 }
 await load(documentOf(sections.join('')));
 console.log(await p.evaluate(()=>[...document.querySelectorAll('section')].map(s=>[...s.children].map(i=>[i.tagName,Math.round(i.getBoundingClientRect().top-s.getBoundingClientRect().top),Math.round(i.getBoundingClientRect().bottom-s.getBoundingClientRect().top)]))));
 await p.pdf({path:'ECHO-Return.pdf',printBackground:true,preferCSSPageSize:true,tagged:true,outline:true});
 await p.locator('section').first().screenshot({path:'print/ECHO-Cover.png'});
 }finally{await b.close()}
}
module.exports={css,documentOf,head,foot,fig,ink,paper,red};
if(require.main===module)make().catch(e=>{console.error(e);process.exitCode=1});

