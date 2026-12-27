#!/usr/bin/env node
/**
 * A replay of two ECHO calculations. Run with node check-ports.mjs
 * from any directory. Needs no npm packages. Inputs are generated locally.
 *
 * Reference equations: KirtusJ/Echo-Hackathon, Echo/Exact.lean
 * Git blob 7d0211e58a807b3ee37ded0e15dde855c2357a28
 * https://github.com/KirtusJ/Echo-Hackathon/blob/50ee6d9ba82a83df9e08894820fd476537bc87b6/Echo/Exact.lean
 *
 * Coordinates are integers throughout. After 8 splits and k merges,
 * divide each pair by sqrt(2)^(8+k) and power by 2^(8+k).
 * Earlier detail ports therefore have DIFFERENT denominators from the root.
 * This tests an implementation and its illustration, not physical evidence.
 */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const n = 8, N = 2**n, p = [3n,4n], zero = [0n,0n];
const D = BigInt(N), W = D*D;
const turn = ([x,y])=>[-y,x], undo = ([x,y])=>[y,-x];
const plus = ([a,b],[c,d])=>[a+c,b+d];
const minus = ([a,b],[c,d])=>[a-c,b-d];
const scale = ([x,y],q)=>[q*x,q*y];
const norm = ([x,y])=>x*x+y*y;
const same = ([x,y],[a,b])=>x===a && y===b;
const flip = a=>scale(a,-1n);
const total = xs=>xs.reduce((sum,v)=>sum+norm(v),0n);
function exactDivide(v,q) {
  assert(v.every(x=>x%q===0n));
  return v.map(x=>x/q);
}
// Iterative forward tree. Every existing leaf splits into two children.
let train=[p];
for(let i=0;i<n;i++) train=train.flatMap(v=>[v,turn(v)]);
assert.equal(train.length,256);
assert.equal(norm(p),25n);
const altered=train.map((v,i)=> i<N/2 ? v : flip(v));
assert.equal(train.filter((v,i)=>!same(v,altered[i])).length,128);

// A separate projection uses only the path index. Each right edge contributes
// one inverse quarter-turn and the high bit selects the sign for root detail.
function direct(xs) {
  const halves=[[0n,0n],[0n,0n]];
  xs.forEach(([a,b],i)=>{
    let bits=0;
    for(let j=i;j;j>>=1) bits+=j&1;
    const unrolled=[[a,b],[b,-a],[-a,-b],[-b,a]][bits%4];
    const k=i>>(n-1);
    halves[k]=plus(halves[k],unrolled);
  });
  return halves;
}
// Pairwise receiver with an exact ledger over ALL output ports.
function receive(xs) {
  assert.equal(xs.length,N);
  assert(xs.every(v=>norm(v)===25n));
  const input=total(xs)*D;
  assert.equal(input,25n*W);
  const details=[];
  let active=xs, spent=0n, L, R;
  for(let k=1;k<=n;k++){
    const next=[];
    for(let i=0;i<active.length;i+=2){
      const a=active[i], b=undo(active[i+1]);
      const s=plus(a,b), d=minus(a,b);
      assert.equal(norm(s)+norm(d),2n*(norm(a)+norm(b)));
      if(k===n) { L=a; R=b; }
      next.push(s);
      details.push(d);
      spent+=norm(d)<<BigInt(n-k);
    }
    active=next;
    assert.equal(spent+(total(active)<<BigInt(n-k)),input);
  }
  assert.equal(details.length,255);
  const [l,r]=direct(xs);
  assert(same(L,l) && same(R,r));
  const source=active[0], detail=details.pop();
  assert(same(source,plus(l,r)) && same(detail,minus(l,r)));
  return {L,R,source,detail,others:details,power:spent+norm(source)};
}
function valid(r,scar) {
  const root=scale(p,D);
  return same(r.source,scar?zero:root) && same(r.detail,scar?root:zero)
    && r.others.length===254 && r.others.every(v=>same(v,zero));
}

// Check the actual power bars and vector shafts, plus accessible labels.
// This is a structure check. It cannot test viewers' comprehension.
const svg=readFileSync(new URL('ports.svg', import.meta.url),'utf8');
function attr(xml,key,name) {
  const matches=xml.match(new RegExp('<(?:g|line) id="'+key+'"[^>]*>','g'))||[];
  assert.equal(matches.length,1,key);
  const val=matches[0].match(new RegExp(' '+name+'="([^"]+)"'));
  assert(val,key+' missing '+name);
  return val[1];
}
function checkFigure(xml,tag,r) {
  const label=(id,text)=>assert.equal(attr(xml,tag+'-'+id,'aria-label'),text,id);
  for(const [side,v] of [['left',r.L],['right',r.R]]){
    const key=tag+'-'+side, get=name=>BigInt(attr(xml,key,name));
    // One diagram unit per 1/18 model unit, y inverted for SVG.
    const shaft=[get('x2')-get('x1'),get('y1')-get('y2')];
    assert(same(scale(shaft,D),scale(v,18n)),key+' direction or length');
    label(side+'-value',v[0]<0n?'−p/2':'p/2');
  }
  for(const [which,v] of [['source',r.source],['detail',r.detail]]){
    const pair=exactDivide(v,D), pow=norm(pair);
    label(which+'-pair','('+pair.join(', ')+')');
    label(which+'-power',String(pow));
    const key=tag+'-'+which+'-bar';
    if(pow===0n) assert(!xml.includes('id="'+key+'"'));
    else {
      const get=name=>BigInt(attr(xml,key,name));
      assert.equal(25n*(get('x2')-get('x1')),110n*pow);
      assert.equal(get('y1'),get('y2'));
    }
  }
  label('total',String(r.power/W));
}
const counters={pairSign:0,coordinateSign:0,adjacentSwap:0,globalSign:0,svg:0};
for(const [tag,xs,scar] of [['clean',train,false],['half',altered,true]]) {
  const r=receive(xs);
  assert(valid(r,scar));
  assert(same(r.L,scale(p,D/2n)) && same(r.R,scale(p,scar?-D/2n:D/2n)));
  checkFigure(svg,tag,r);
  console.log(tag+'  | source ('+exactDivide(r.source,D).join(', ')+'), root detail ('+
    exactDivide(r.detail,D).join(', ')+'), 254 other details zero, total power '+r.power/W);
  const reject=ys=>{
    const q=receive(ys);
    assert.equal(q.power,r.power);
    assert(!valid(q,scar));
    return q;
  };
  for(let i=0;i<N;i++) {
    const v=xs[i];
    for(let j=0;j<3;j++){
      const changed=xs.slice();
      changed[i]=j===2 ? flip(v) : v.map((x,k)=>k===j?-x:x);
      reject(changed);
      counters[j===2?'pairSign':'coordinateSign']++;
    }
    if(!(i%2)){
      const swapped=xs.slice();
      [swapped[i],swapped[i+1]]=[xs[i+1],xs[i]];
      reject(swapped);
      counters.adjacentSwap++;
    }
  }
  // Even power at EACH output cannot detect a global phase inversion.
  const q=reject(xs.map(flip));
  for(const key of ['source','detail']) assert.equal(norm(r[key]),norm(q[key]));
  assert(q.others.every(v=>same(v,zero)));
  counters.globalSign++;
  for(const [key,attrName,wrong] of [['right','x2','389'],[scar?'detail-bar':'source-bar','x2','760'],['total','aria-label','24']]){
    const id=tag+'-'+key;
    const alteredSVG=svg.replace(new RegExp('(<(?:g|line) id="'+id+'"[^>]* '+attrName+'=")[^"]+"'),(_,prefix)=>prefix+wrong+'"');
    assert.notEqual(alteredSVG,svg);
    assert.throws(()=>checkFigure(alteredSVG,tag,r),assert.AssertionError);
    counters.svg++;
  }
}
assert.deepEqual(counters,{pairSign:512,coordinateSign:1024,adjacentSwap:256,globalSign:2,svg:6});
console.log('Rejected all power-preserving numerical controls and all deliberate SVG faults.');
console.log(JSON.stringify(counters));
