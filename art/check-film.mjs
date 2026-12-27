// Inspect the delivered video, without importing a renderer, a reference image
// or a signed trace. Only the layout and the times come from the storyboard.
// node art/check-film.mjs path/to/ECHO.mp4 [path/to/report.json]
// FFMPEG may name a local binary. The default is ffmpeg on PATH.
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {createReadStream, statSync, writeFileSync} from 'node:fs';
import {basename, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {checkTiming} from './timing.mjs';

const ffmpeg = process.env.FFMPEG || 'ffmpeg';
const width = 3840, height = 2160;
const limits = {
  minRayGap: 96, maxAngleErrorDegrees: 5,
  minStrokeGap: 48, maxLengthClassError: 0.25,
  minReturnRingGap: 70, minRingLevel: 60,
  blankRadius: 130, maxBlankLevel: 24, activeRadius: 185,
  shaftAllowance: 5, maxOffShaftLevel: 48, minShaftLevel: 120
};

// No scaling. PGM includes the actual raster dimensions and a single channel.
// A seek before input uses FFmpeg's accurate seek when transcoding.
export function readFrame(file, second) {
  const args = [
    '-hide_banner', '-nostdin', '-loglevel', 'error', '-xerror',
    '-threads', '1', '-filter_threads', '1',
    '-ss', String(second), '-accurate_seek', '-i', resolve(file),
    '-map', '0:v:0', '-an', '-sn', '-dn', '-frames:v', '1',
    '-f', 'image2pipe', '-vcodec', 'pgm', '-pix_fmt', 'gray',
    '-threads', '1', 'pipe:1'
  ];
  const r = spawnSync(ffmpeg, args, {maxBuffer: 20 * 1024 * 1024, timeout: 120000});
  if (r.error) throw r.error;
  if (r.status !== 0) throw Error('Frame extraction failed. ' + r.stderr.toString());
  const header = /^P5\s+(\d+)\s+(\d+)\s+255\r?\n/.exec(r.stdout.toString('ascii', 0, 64));
  if (!header || +header[1] !== width || +header[2] !== height)
    throw Error('Expected a native 3840 × 2160 frame at ' + second + ' s.');
  const plane = r.stdout.subarray(header[0].length);
  if (plane.length !== width * height) throw Error('Incorrect PGM frame length.');
  return plane;
}

// J rotates (3,4) by a positive quarter-turn. A missed sign adds two turns.
const axes = [[3,4], [-4,3], [-3,-4], [4,-3]];
function phase(slot) {
  let count = 0;
  for (let n = slot; n; n &= n - 1) count++;
  return count % 4;
}
const round = x => Math.round(1000 * x) / 1000;
function minimum(prev, value, context) {
  return !prev || value < prev.value ? {value, ...context} : prev;
}
function maximum(prev, value, context) {
  return !prev || value > prev.value ? {value, ...context} : prev;
}
function result(item) {
  return {...item, value: round(item.value)};
}

// Exclude the center, colored rim and endpoint. Fit the signed angle to
// the first moment of bright pixels, then classify among four quarter turns.
// Also compare the best ray against its brightest competitor in gray levels.
function readNeedle(plane, cx, cy) {
  let X = 0, Y = 0;
  const sums = [0,0,0,0], counts = [0,0,0,0];
  for (let py = Math.floor(cy)-14; py <= cy+14; py++) {
    for (let px = Math.floor(cx)-14; px <= cx+14; px++) {
      const x = px + 0.5 - cx, y = cy - py - 0.5;
      const rr = x*x + y*y;
      if (rr < 4*4 || rr > 13.5*13.5) continue;
      const v = plane[py*width + px], w = Math.max(0, v-32);
      X += x*w;
      Y += y*w;
      for (let j = 0; j < axes.length; j++) {
        const [a,b] = axes[j];
        if (a*x + b*y > 0 && Math.abs(b*x - a*y) <= 4.25) {
          sums[j] += v;
          counts[j]++;
        }
      }
    }
  }
  const means = sums.map((s,j) => s/counts[j]);
  const observed = means.indexOf(Math.max(...means));
  const runner = Math.max(...means.filter((_,j) => j !== observed));
  const [a,b] = axes[observed];
  const angle = X || Y ? Math.abs(Math.atan2(b*X-a*Y, a*X+b*Y))*180/Math.PI : 180;
  return {observed, gap: means[observed] - runner, angle, peak:means[observed]};
}

export function checkNeedles(plane) {
  let minGap, maxError, invalid = 0;
  const correct = [0,0], examples = [];
  const mismatches = {duplicateCleanPanel: 0, discardHalfTurns: 0, constantPhase: 0};
  // 103 s is after the fault was applied and before either panel fades.
  for (let panel = 0; panel < 2; panel++) {
    for (let slot = 0; slot < 256; slot++) {
      const cx = 2*(106 + 905*panel + 25.24*(slot%32));
      const cy = 2*(391 + 58*Math.floor(slot/32));
      const {observed, gap, angle} = readNeedle(plane, cx, cy);
      const clean = phase(slot);
      const expected = (clean + (panel && slot >= 128 ? 2 : 0)) % 4;
      const at = {panel: panel ? 'fault' : 'clean', slot};
      minGap = minimum(minGap, gap, at);
      maxError = maximum(maxError, angle, at);
      if (observed === expected) correct[panel]++;
      if (observed !== clean) mismatches.duplicateCleanPanel++;
      if (observed !== (expected & 1)) mismatches.discardHalfTurns++;
      if (observed !== 0) mismatches.constantPhase++;
      if (observed !== expected || !(gap >= limits.minRayGap && angle <= limits.maxAngleErrorDegrees)) {
        invalid++;
        if (examples.length < 8) examples.push({...at, expected, observed, gap:round(gap), degrees:round(angle)});
      }
    }
  }
  return {
    timeSeconds:103, tested:512, cleanCorrect:correct[0], faultCorrect:correct[1],
    minRayGap:result(minGap), maxAngleErrorDegrees:result(maxError),
    alternativeMismatches:mismatches, invalid, examples
  };
}

// Average the two central pixel columns in a signed interval on one side
// of a stroke. The near bands exclude the horizontal baseline. Only a
// four-unit stroke should reach the outer band, beyond the three-unit cap.
function band(plane, x, y, sign, lo, hi) {
  let sum = 0, n = 0;
  for (let py = Math.floor(y-hi); py <= Math.ceil(y+hi); py++) {
    const distance = sign*(y - py - 0.5);
    if (distance < lo || distance > hi) continue;
    sum += plane[py*width+x-1] + plane[py*width+x];
    n += 2;
  }
  return sum/n;
}

export function checkTrain(plane) {
  let minGap, maxError, invalid = 0, signs = 0, exact = 0;
  const examples = [];
  const mismatches = {unsignedSamples: 0, repeatedSource: 0};
  const source = [3,4,-3,-4];
  for (let slot = 0; slot < 256; slot++) {
    const [a,b] = axes[phase(slot)], values = [a,b,-a,-b];
    const y = 2*(188 + 45.4*Math.floor(slot/16));
    for (let k = 0; k < 4; k++) {
      const x = 2*(927 + (slot%16)*54 + 9*k);
      const top = band(plane, x, y, 1, 6, 18);
      const bottom = band(plane, x, y, -1, 6, 18);
      const sign = top > bottom ? 1 : -1;
      const gap = Math.abs(top-bottom);
      const tail = band(plane, x, y, sign, 29.5, 32.5);
      const ratio = (tail-Math.min(top,bottom))/Math.max(1,gap);
      const observed = sign*(ratio > 0.5 ? 4 : 3);
      const error = Math.abs(ratio - Number(Math.abs(observed) === 4));
      const at = {slot, sample:k};
      minGap = minimum(minGap, gap, at);
      maxError = maximum(maxError, error, at);
      if (Math.sign(values[k]) === sign) signs++;
      if (observed === values[k]) exact++;
      if (observed !== Math.abs(values[k])) mismatches.unsignedSamples++;
      if (observed !== source[k]) mismatches.repeatedSource++;
      if (observed !== values[k] || !(gap >= limits.minStrokeGap && error <= limits.maxLengthClassError)) {
        invalid++;
        if (examples.length < 8) examples.push({...at, expected:values[k], observed, gap:round(gap), ratio:round(ratio)});
      }
    }
  }
  return {
    timeSeconds:43, tested:1024, signsCorrect:signs, signedLengthsCorrect:exact,
    minStrokeGap:result(minGap), maxLengthClassError:result(maxError),
    alternativeMismatches:mismatches, invalid, examples
  };
}

// After the panel transition there are four large return ports. A zero is
// explicitly drawn as a small hollow ring. A missing drawing must fail too.
function ringLevel(plane, cx, cy, radius) {
  let sum = 0, low = 255;
  // Less than one pixel in arc length between successive samples.
  const samples = 1440;
  for (let i=0; i<samples; i++) {
    const angle = 2*Math.PI*i/samples;
    const x = Math.floor(cx + radius*Math.cos(angle));
    const y = Math.floor(cy - radius*Math.sin(angle));
    const level = plane[y*width+x];
    sum += level;
    low = Math.min(low, level);
  }
  return {mean:sum/samples, low};
}

// Issue 8. A hollow ring must be dark in every direction. Test every
// pixel center in a disk stopping five pixels short of the small rim.
// For occupied ports also reject extra shafts or a truncated source ray.
function interior(plane, cx, cy) {
  let diskPeak = 0, offShaftPeak = 0;
  const spine = new Uint8Array(175); // one bin per pixel from 5 to 180
  const r = limits.activeRadius;
  for (let py=cy-r; py<cy+r; py++) {
    const y = cy-py-0.5;
    for (let px=cx-r; px<cx+r; px++) {
      const x = px+0.5-cx, rr = x*x+y*y;
      if (rr >= r*r) continue;
      const v = plane[py*width+px];
      if (rr < limits.blankRadius**2) diskPeak = Math.max(diskPeak, v);
      const along = (3*x+4*y)/5, across = Math.abs(4*x-3*y)/5;
      if (along < -limits.shaftAllowance || across > limits.shaftAllowance)
        offShaftPeak = Math.max(offShaftPeak, v);
      if (along >= 5 && along < 180 && across <= 1.5) {
        const index = Math.floor(along)-5;
        spine[index] = Math.max(spine[index], v);
      }
    }
  }
  return {diskPeak, offShaftPeak, minSpine:Math.min(...spine)};
}

export function checkReturns(plane) {
  const ports = [];
  for (let panel=0; panel<2; panel++) {
    for (let port=0; port<2; port++) {
      const cx = 2*(257 + 905*panel + 386*port), cy = 2*549;
      const inner = ringLevel(plane, cx, cy, 202*0.67);
      const outer = ringLevel(plane, cx, cy, 202);
      const scan = interior(plane, cx, cy);
      const {observed, gap, angle, peak} = readNeedle(plane, cx, cy);
      const active = outer.mean-inner.mean >= limits.minReturnRingGap &&
        outer.low >= limits.minRingLevel && gap >= limits.minRayGap &&
        scan.offShaftPeak <= limits.maxOffShaftLevel && scan.minSpine >= limits.minShaftLevel &&
        angle <= limits.maxAngleErrorDegrees && observed === 0;
      const blank = inner.mean-outer.mean >= limits.minReturnRingGap &&
        inner.low >= limits.minRingLevel && scan.diskPeak <= limits.maxBlankLevel;
      const expected = panel === port ? 'source direction' : 'blank';
      const measured = active ? 'source direction' : blank ? 'blank' : 'undetermined';
      ports.push({
        panel:panel ? 'fault' : 'clean', port:port ? 'root detail' : 'source',
        expected, measured, innerRing:round(inner.mean), outerRing:round(outer.mean),
        minExpectedRingLevel:panel === port ? outer.low : inner.low, ...scan, peak:round(peak),
        rayGap:round(gap), angleErrorDegrees:active ? round(angle) : null
      });
    }
  }
  return {timeSeconds:106, tested:4, invalid:ports.filter(p => p.expected !== p.measured).length, ports};
}

// Challenge each port separately on a fresh copy. Record success only when
// exactly the edited port fails. All coordinates are native pixel positions.
export function returnMutations(plane) {
  const work = Buffer.from(plane), rejected = {};
  const cy = 1098;
  const rect = (x,y,w,h,v) => {
    for (let j=y; j<y+h; j++) work.fill(v, j*width+x, j*width+x+w);
  };
  for (const [name,index,cx,blank] of [
    ['cleanSource',0,514,false], ['cleanDetail',1,1286,true],
    ['faultSource',2,2324,true], ['faultDetail',3,3096,false]
  ]) {
    const tests = rejected[name] = {};
    const probe = (key, edit) => {
      work.set(plane);
      edit();
      const {invalid, ports} = checkReturns(work);
      const p = ports[index];
      tests[key] = invalid === 1 && p.expected !== p.measured ? 1 : 0;
    };
    if (blank) {
      // Exactly the 120 by 4 horizontal shaft reported in issue 8.
      probe('horizontal', () => rect(cx,cy-2,120,4,255));
      probe('diagonal', () => {
        for (let i=0; i<85; i++) rect(cx+i,cy-i-2,1,4,255);
      });
      probe('isolatedMark', () => rect(cx-60,cy+60,4,4,255));
      probe('missingRing', () => rect(cx-143,cy-143,286,286,0));
    } else {
      // Leave the small central probe untouched in all these trials.
      probe('secondShaft', () => rect(cx+25,cy-2,120,4,255));
      probe('brokenShaft', () => rect(cx+30,cy-105,45,63,0));
      probe('brokenRing', () => rect(cx+198,cy-15,9,30,0));
    }
  }
  return rejected;
}

// Mutate copies of decoded pixels, without changing any prediction. These
// catch a checker that silently trusts the phase formula or the rim colors.
export function mutations(train, needles) {
  // Reverse one isolated vertical stroke around its baseline at (1854,376).
  const stroke = Buffer.from(train);
  for (let y = 336; y < 416; y++) {
    for (let x = 1849; x < 1859; x++) stroke[y*width+x] = train[(751-y)*width+x];
  }
  // Rotate one complete clean glyph through a half turn about (212,782).
  const flipped = Buffer.from(needles);
  for (let y = 759; y < 805; y++) {
    for (let x = 189; x < 235; x++) flipped[y*width+x] = needles[(1563-y)*width+423-x];
  }
  // Replace the fault shafts with clean ones, retaining their colored rims.
  const duplicated = Buffer.from(needles);
  for (let slot = 128; slot < 256; slot++) {
    const cx = 2*(106 + 25.24*(slot%32)), cy = 2*(391 + 58*Math.floor(slot/32));
    for (let y = cy-14; y < cy+14; y++) {
      for (let x = Math.floor(cx)-14; x <= cx+14; x++) {
        if ((x+0.5-cx)**2 + (y+0.5-cy)**2 < 196)
          duplicated[y*width+x+1810] = needles[y*width+x];
      }
    }
  }
  return {
    reversedStroke: checkTrain(stroke).invalid,
    reversedNeedle: checkNeedles(flipped).invalid,
    duplicateFaultShafts: checkNeedles(duplicated).invalid
  };
}

async function run() {
  const [file, output, ...extra] = process.argv.slice(2);
  if (!file || extra.length) throw Error('Usage: node art/check-film.mjs movie.mp4 [report.json]');
  checkTiming(file, output);
  const before = statSync(file), digest = createHash('sha256');
  for await (const chunk of createReadStream(file)) digest.update(chunk);
  const strokes = readFrame(file, 43), shafts = readFrame(file, 103);
  const train = checkTrain(strokes), needles = checkNeedles(shafts);
  const frame = readFrame(file, 106), returns = checkReturns(frame);
  const mutationRejections = mutations(strokes, shafts);
  const returnRejections = returnMutations(frame);
  const after = statSync(file);
  if (before.mtimeMs !== after.mtimeMs || before.size !== after.size)
    throw Error('The input changed during the check.');
  const decoder = spawnSync(ffmpeg, ['-version'], {encoding:'utf8'}).stdout.split(/\r?\n/)[0];
  const ok = returns.invalid === 0 &&
    Object.values(returnRejections).every(port => Object.values(port).every(v => v === 1)) &&
    mutationRejections.reversedStroke === 1 && mutationRejections.reversedNeedle === 1 &&
    mutationRejections.duplicateFaultShafts === 128 && [train,needles].every(r => !r.invalid &&
    Object.values(r.alternativeMismatches).every(count => count > 0));
  const report = {
    ok, movie:basename(file), bytes:before.size, sha256:digest.digest('hex'),
    decoder, width, height,
    scope:'Three native-size decoded frames. Geometry from the storyboard. Expected phases use popcount and (3,4), with a half-turn on slots 128 through 255 of the fault panel. Return ports test glyphs, not numeric labels.',
    units:'Gaps in 8-bit gray levels. Angles compare the bright-pixel moment with the classified ray. Length error is the deviation of normalized tip brightness from zero or one.',
    returnTest:'Blank ports require a continuous sampled rim and every pixel in the inner disk to be dark. Active ports require a continuous source shaft, a dark off-shaft region and the larger rim. Radii in pixels. A return rejection of 1 means exactly the mutated port failed.',
    limits, train, needles, returns, mutationRejections, returnRejections
  };
  const json = JSON.stringify(report, null, 2) + '\n';
  if (output) writeFileSync(output, json);
  process.stdout.write(json);
  if (!ok) process.exitCode = 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  run().catch(e => { console.error(e.message); process.exitCode = 1; });
}
