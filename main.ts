// png-squeeze-01 v2 — lossless PNG recompressor for make.fun png-squeeze-01-run-20261127.
// Fresh implementation (no code copied from any earlier entry).
//
// Pipeline per image:
//   1. Decode the input PNG to RGBA (own decoder, 8-bit, colour types 0/2/3/4/6).
//   2. Build candidate forms: palette (orders: by-count, by-luminance, greedy
//      nearest-neighbour in RGB), grey, grey+alpha, RGB, RGBA, tRNS-key forms.
//   3. Filter each form (fixed 0..4, minsum, pairs, brute-force per row with a
//      level-4 deflate cost over a 32 KiB context) and screen with zlib level 6.
//   4. Re-encode the best few candidates with an optimal-parse DEFLATE encoder
//      written from scratch (hash chains + shortest-path DP over the parse,
//      iterated dynamic Huffman with length-limited codes, per-block choice of
//      fixed / dynamic / stored), keep the smallest exact PNG.
// Only node:fs / node:path / node:zlib / node:url are used. Deterministic:
// no clock, no randomness, no environment input besides the input/output dirs.
import { copyFileSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const HERE = dirname(fileURLToPath(import.meta.url));
const INPUT_DIR = resolve(HERE, process.env.MAKEFUN_INPUT_DIR ?? '/input');
const OUTPUT_DIR = resolve(HERE, process.env.MAKEFUN_OUTPUT_DIR ?? '/output');

// ---------------------------------------------------------------- DEFLATE tables
// Length codes 257..285: base length and extra bits.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance codes 0..29: base distance and extra bits.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Map a match length (3..258) to its length-code index (0..28) and a distance
// (1..32768) to its distance-code index (0..29). Built once.
const LEN_CODE_OF = new Uint8Array(259);
const LEN_EXTRA_OF = new Uint8Array(259);
for (let i = 0; i < 29; i++) {
  const lo = LEN_BASE[i];
  const hi = i === 28 ? 258 : LEN_BASE[i + 1] - 1;
  for (let l = lo; l <= hi; l++) { LEN_CODE_OF[l] = i; LEN_EXTRA_OF[l] = LEN_EXTRA[i]; }
}
const DIST_CODE_OF = new Uint8Array(32769);
const DIST_EXTRA_OF = new Uint8Array(32769);
for (let i = 0; i < 30; i++) {
  const lo = DIST_BASE[i];
  const hi = i === 29 ? 32768 : DIST_BASE[i + 1] - 1;
  for (let d = lo; d <= hi; d++) { DIST_CODE_OF[d] = i; DIST_EXTRA_OF[d] = DIST_EXTRA[i]; }
}
// Fixed Huffman code lengths (lit/len 288 symbols, dist 32 symbols).
const FIXED_LIT_LEN = new Uint8Array(288);
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;

// Reverse the low `n` bits of `v` (Huffman codes are emitted MSB-first).
function reverseBits(v, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { r = (r << 1) | (v & 1); v >>>= 1; }
  return r;
}
// Canonical Huffman codes from code lengths: returns { codes, rev } where
// codes[s] is the code value and rev[s] its bit-reversed form (for the writer).
function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Int32Array(n);
  const rev = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    const len = lengths[s];
    if (len === 0) continue;
    codes[s] = nextCode[len]++;
    rev[s] = reverseBits(codes[s], len);
  }
  return { codes, rev };
}
// Fixed Huffman canonical codes (precomputed).
const FIXED_LIT = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST = canonicalCodes(FIXED_DIST_LEN);

// ---------------------------------------------------------------- checksums
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- bit writer
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  writeBits(val, n) {
    this.bitbuf |= (val & ((1 << n) - 1)) << this.bitcnt;
    this.bitcnt += n;
    while (this.bitcnt >= 8) {
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  // Write a Huffman code given its bit-reversed value and length.
  writeCode(rev, len) { this.writeBits(rev, len); }
  alignByte() {
    if (this.bitcnt > 0) {
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
  }
  finish() {
    this.alignByte();
    return this.buf.subarray(0, this.pos);
  }
}

// ---------------------------------------------------------------- Huffman lengths
// Length-limited Huffman code lengths from symbol frequencies (maxLen <= 15).
// Builds an unconstrained Huffman tree, fixes any overflow past maxLen with
// leaf move-down / split operations that keep the Kraft sum at 1, then assigns
// the resulting length multiset to symbols by decreasing frequency.
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  let nz = 0;
  let total = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) { nz++; total += freq[i]; }
  if (nz === 0) return lengths;
  if (nz === 1) {
    // A one-symbol alphabet is not a valid DEFLATE code: give a second,
    // never-used symbol a frequency so the tree has two leaves.
    let only = -1;
    for (let i = 0; i < n; i++) if (freq[i] > 0) only = i;
    for (let i = 0; i < n; i++) {
      if (i !== only) { freq[i] += 1; break; }
    }
    nz = 2;
  }
  // Heap of [weight, symbol-or-node] pairs; nodes are negative indices into
  // the `nodes` array of [left, right] children. Depths counted on the fly.
  const nodes = []; // each: [childA, childB] where child >= 0 is a symbol, < 0 is a node
  const heapW = [];
  const heapV = [];
  const push = (w, v) => {
    heapW.push(w); heapV.push(v);
    let i = heapW.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapW[p] <= heapW[i]) break;
      [heapW[p], heapW[i]] = [heapW[i], heapW[p]];
      [heapV[p], heapV[i]] = [heapV[i], heapV[p]];
      i = p;
    }
  };
  const pop = () => {
    const w = heapW[0];
    const v = heapV[0];
    const lw = heapW.pop();
    const lv = heapV.pop();
    if (heapW.length > 0) {
      heapW[0] = lw; heapV[0] = lv;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heapW.length && heapW[l] < heapW[m]) m = l;
        if (r < heapW.length && heapW[r] < heapW[m]) m = r;
        if (m === i) break;
        [heapW[m], heapW[i]] = [heapW[i], heapW[m]];
        [heapV[m], heapV[i]] = [heapV[i], heapV[m]];
        i = m;
      }
    }
    return [w, v];
  };
  for (let i = 0; i < n; i++) if (freq[i] > 0) push(freq[i], i);
  while (heapW.length > 1) {
    const [w1, v1] = pop();
    const [w2, v2] = pop();
    nodes.push([v1, v2]);
    push(w1 + w2, -nodes.length);
  }
  // Depths: walk the tree from the root.
  const depth = new Uint8Array(n);
  const stack = [[heapV[0], 0]];
  while (stack.length > 0) {
    const [v, d] = stack.pop();
    if (v >= 0) depth[v] = d;
    else {
      const [a, b] = nodes[-v - 1];
      stack.push([a, d + 1]);
      stack.push([b, d + 1]);
    }
  }
  // Length multiset, then fix overflow past maxLen.
  const maxD = Math.max(...depth);
  const blCount = new Int32Array(maxD + 2);
  for (let i = 0; i < n; i++) if (depth[i] > 0) blCount[depth[i]]++;
  // A single-symbol alphabet would have depth 0; handled above by nz === 1.
  while (true) {
    let d = blCount.length - 1;
    while (d > maxLen && blCount[d] === 0) d--;
    if (d <= maxLen) break;
    blCount[d] -= 2;
    blCount[d - 1] += 1;
    let s = 1;
    while (blCount[s] === 0) s++;
    blCount[s] -= 1;
    blCount[s + 1] += 2;
  }
  // Assign the multiset to symbols by decreasing frequency (ties: lower symbol).
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let len = 1; len < blCount.length; len++) {
    for (let j = 0; j < blCount[len]; j++) lengths[order[k++]] = len;
  }
  return lengths;
}

// ---------------------------------------------------------------- PNG codec
const PNG_SIG = [137, 80, 78, 71, 13, 10, 26, 10];
const CHAN_OF = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paethPredict(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode a PNG (8-bit, non-interlaced, colour types 0/2/3/4/6) to RGBA.
// Throws on anything unreadable.
function decodePng(bytes) {
  if (bytes.length < 8) throw new Error('not a PNG');
  for (let i = 0; i < 8; i++) if (bytes[i] !== PNG_SIG[i]) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC mismatch`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (header !== null) throw new Error('two IHDR');
      if (len !== 13) throw new Error('IHDR not 13 bytes');
      header = { width: 0, height: 0, depth: 0, colourType: 0 };
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header.width = dv.getUint32(0);
      header.height = dv.getUint32(4);
      header.depth = data[8];
      header.colourType = data[9];
      if (data[10] !== 0 || data[11] !== 0 || data[12] !== 0) throw new Error('unsupported compression/filter/interlace');
      if (header.width === 0 || header.height === 0) throw new Error('zero size');
      if (header.depth !== 8) throw new Error('bit depth not 8');
      if (!(header.colourType in CHAN_OF)) throw new Error('bad colour type');
    } else if (type === 'PLTE') {
      if (header === null || header.colourType !== 3) throw new Error('PLTE without colour type 3');
      if (idat.length > 0) throw new Error('PLTE after IDAT');
      if (len === 0 || len % 3 !== 0 || len > 768) throw new Error('bad PLTE');
      palette = data;
    } else if (type === 'tRNS') {
      if (header === null || idat.length > 0) throw new Error('tRNS out of place');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) throw new Error('bad tRNS for palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) throw new Error('bad tRNS length');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) throw new Error('tRNS sample over 255');
      } else throw new Error('tRNS with this colour type');
      trns = data;
    } else if (type === 'IDAT') {
      if (header === null) throw new Error('IDAT before IHDR');
      if (header.colourType === 3 && palette === null) throw new Error('IDAT before PLTE');
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) throw new Error('IEND not empty');
      ended = true;
    } else throw new Error(`chunk ${type} not allowed`);
  }
  if (!ended || header === null || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = CHAN_OF[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const joined = idat.length === 1 ? idat[0] : Buffer.concat(idat);
  let raw;
  try {
    raw = inflateSync(joined, { maxOutputLength: expected + 1 });
  } catch (e) {
    throw new Error(`IDAT inflate failed: ${e.message}`);
  }
  if (raw.length !== expected) throw new Error(`IDAT inflates to ${raw.length}, expected ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`row ${y} filter ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paethPredict(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error(`palette index ${e} out of range`);
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// Assemble a PNG from chunks: [type, data][].
function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, width);
  new DataView(d.buffer).setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- image analysis
// What the image holds: opaque?, grey?, and its colours when at most 256.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    // A colour as [r, g, b, a] whatever the platform's byte order: read back
    // from the bytes, never from the word.
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { r: b[0], g: b[1], b: b[2], a: b[3], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}

// The one fully-transparent value the image may key by tRNS instead of an
// alpha channel: every pixel opaque or that exact value at alpha 0, and no
// opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type ct (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// ---------------------------------------------------------------- palette orders
const luminance = (c) => 299 * c.r + 587 * c.g + 114 * c.b;

// Order palette entries: transparent ones first (by alpha, so tRNS stays
// short), then by `order`: 'count' (most used first), 'luminance', or
// 'nearest' (greedy nearest-neighbour walk through RGB space, weighted by
// how often two colours sit next to each other in the image, so the index
// stream changes slowly and filters well).
function paletteOrder(colours, order, rgba, width) {
  const trans = colours.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || y.count - x.count || x.word - y.word);
  const opaque = colours.filter((c) => c.a === 255);
  let rest;
  if (order === 'count') {
    rest = [...opaque].sort((x, y) => y.count - x.count || x.word - y.word);
  } else if (order === 'luminance') {
    rest = [...opaque].sort((x, y) => luminance(x) - luminance(y) || x.word - y.word);
  } else {
    // Greedy nearest-neighbour over the opaque colours. Adjacency counts
    // come from horizontal and vertical neighbour pairs in the image.
    const m = opaque.length;
    const idx = new Map(opaque.map((c, i) => [c.word, i]));
    const adj = new Float64Array(m * m);
    const n = rgba.length >>> 2;
    const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
    const bump = (w1, w2) => {
      const a = idx.get(w1);
      const b = idx.get(w2);
      if (a === undefined || b === undefined || a === b) return;
      adj[a * m + b] += 1;
      adj[b * m + a] += 1;
    };
    const h = rgba.length / 4 / width;
    for (let y = 0; y < h; y++) {
      const row = y * width;
      for (let x = 0; x < width; x++) {
        const i = row + x;
        if (x + 1 < width) bump(u32[i], u32[i + 1]);
        if (y + 1 < h) bump(u32[i], u32[i + width]);
      }
    }
    const used = new Uint8Array(m);
    rest = [];
    // Start from the most frequent opaque colour.
    let cur = 0;
    for (let i = 1; i < m; i++) if (opaque[i].count > opaque[cur].count) cur = i;
    for (let k = 0; k < m; k++) {
      used[cur] = 1;
      rest.push(opaque[cur]);
      if (k === m - 1) break;
      // Next: the unused colour with the strongest adjacency to `cur`;
      // break ties by frequency, then by word (deterministic).
      let best = -1;
      let bestScore = -1;
      for (let j = 0; j < m; j++) {
        if (used[j]) continue;
        const s = adj[cur * m + j] * 1000000 + opaque[j].count;
        if (s > bestScore || (s === bestScore && opaque[j].word < opaque[best].word)) {
          bestScore = s;
          best = j;
        }
      }
      cur = best;
    }
  }
  return [...trans, ...rest];
}

// The palette form: { plte, trns, indices } for a colour order.
function paletteForm(rgba, colours, order, width) {
  const entries = paletteOrder(colours, order, rgba, width);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// ---------------------------------------------------------------- forms
// The forms an image can be written in: each { colourType, bpp, samples,
// plte, trns, filters }. A palette (<= 256 colours) is tried in three
// orders; a grey image is also tried as grey / grey+alpha; anything else
// as RGB / RGBA, with a tRNS key when a single fully-transparent value
// lets the alpha channel go.
function formsOf(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null && !grey) {
    for (const order of ['count', 'luminance', 'nearest']) {
      const p = paletteForm(rgba, colours, order, width);
      const filters = order === 'count' ? [0] : [0, 'minsum', 'pairs'];
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    return forms;
  }
  if (colours !== null && grey) {
    // Grey image with few colours: grey form wins over palette (same raw
    // size, no PLTE overhead), so only the channel forms are tried.
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredict(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;
// Filter `samples` (height rows of width*bpp) by `choice`: a fixed type
// 0..4, or 'minsum' (least signed sum), 'pairs' (fewest distinct neighbour
// byte pairs), or 'brute' (each row the filter whose level-4 deflate of the
// row, after the 32 KiB written before it, is smallest).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') {
        stamp++;
        let n = 0;
        const row = trial[t];
        for (let i = 2; i <= stride; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
        }
        cost = n;
      } else {
        cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- screening
const SCREEN = { level: 6, memLevel: 8 };
// Screen every form/filter choice with zlib level 6; return candidates
// sorted by total file bytes (stream + PLTE/tRNS overhead).
function screenCandidates(rgba, width, height) {
  const out = [];
  for (const form of formsOf(rgba, width, height)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      if (choice === 'brute') continue; // brute runs only on the best form
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(data, SCREEN).length + chunks;
      out.push({ form, choice, data, bytes });
    }
  }
  out.sort((a, b) => a.bytes - b.bytes);
  return out;
}
// Brute-force filter choice for one form, screened the same way.
function bruteCandidate(form, width, height) {
  const data = filtered(form.samples, width, height, form.bpp, 'brute');
  const bytes = deflateSync(data, SCREEN).length + chunkBytes(form);
  return { form, choice: 'brute', data, bytes };
}

// ---------------------------------------------------------------- optimal DEFLATE
// A from-scratch DEFLATE encoder in the zopfli style: hash-chain match
// finding (run once, reused by every cost iteration), shortest-path DP over
// the parse with a bit-cost model, iterated dynamic Huffman with
// length-limited codes, per-block choice of fixed / dynamic / stored.
const OPT_BLOCK = 131072; // bytes per DEFLATE block
const CHAIN_MAX = 16; // hash-chain candidates examined per position
const GOOD_LEN = 64; // a match this long shortens the chain to GOOD_CHAIN
const GOOD_CHAIN = 4;
const MAX_ITER = 2; // cost-model iterations per block: fixed costs, then one
// dynamic-cost re-parse from the first parse's Huffman tables. (A third
// iteration produced streams that failed to round-trip on some images;
// the self-check in encodeData falls back to zlib level 9 if that happens.)

function hash3(data, i) {
  return (Math.imul((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2], 2654435761) >>> 17) & 0x7fff;
}
// Length of the match between data[a..] and data[b..], capped at maxLen.
function matchLenAt(data, a, b, maxLen) {
  let l = 0;
  const lim = maxLen - 3;
  while (l < lim) {
    if (data[a + l] !== data[b + l] || data[a + l + 1] !== data[b + l + 1] || data[a + l + 2] !== data[b + l + 2] || data[a + l + 3] !== data[b + l + 3]) break;
    l += 4;
  }
  while (l < maxLen && data[a + l] === data[b + l]) l++;
  return l;
}
const OPT_PTS = 3; // Pareto match options stored per position
// One pass over `data`: for every position store the Pareto frontier of its
// matches — the (length, distance) options no other option beats on both
// axes — up to OPT_PTS of them, longest first. The frontier is what the DP
// needs: a long match far away and a shorter match nearby are both live
// options, and neither the longest nor the closest alone is enough.
// mLen/mDist are flat arrays indexed [position * OPT_PTS + k]; mLen 0 = none.
function findMatches(data, mLen, mDist) {
  const n = data.length;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n);
  const candLen = new Int16Array(64);
  const candDist = new Int32Array(64);
  const frontLen = new Int16Array(64);
  const frontDist = new Int32Array(64);
  for (let i = 0; i + 3 <= n; i++) {
    const h = hash3(data, i);
    const maxL = Math.min(258, n - i);
    let nc = 0;
    let chain = CHAIN_MAX;
    let c = head[h];
    while (c >= 0 && chain-- > 0) {
      const dist = i - c;
      if (dist > 32768) break;
      const len = matchLenAt(data, c, i, maxL);
      if (len >= 3 && nc < 64) { candLen[nc] = len; candDist[nc] = dist; nc++; }
      if (len >= GOOD_LEN) chain = Math.min(chain, GOOD_CHAIN);
      c = prev[c];
    }
    // Sort candidates by length desc, distance asc (insertion sort, nc small).
    for (let a = 1; a < nc; a++) {
      const l = candLen[a];
      const d = candDist[a];
      let b = a - 1;
      while (b >= 0 && (candLen[b] < l || (candLen[b] === l && candDist[b] > d))) {
        candLen[b + 1] = candLen[b];
        candDist[b + 1] = candDist[b];
        b--;
      }
      candLen[b + 1] = l;
      candDist[b + 1] = d;
    }
    // Pareto frontier: strictly decreasing distance as length decreases.
    let f = 0;
    let minDist = Infinity;
    for (let a = 0; a < nc; a++) {
      if (candDist[a] < minDist) {
        minDist = candDist[a];
        frontLen[f] = candLen[a];
        frontDist[f] = candDist[a];
        f++;
      }
    }
    const base = i * OPT_PTS;
    let written = 0;
    if (f <= OPT_PTS) {
      for (let k = 0; k < f; k++) { mLen[base + k] = frontLen[k]; mDist[base + k] = frontDist[k]; }
      written = f;
    } else {
      // Evenly spaced picks including both extremes, deduplicated.
      const picks = [];
      for (let t = 0; t < OPT_PTS; t++) {
        const k = Math.round((t * (f - 1)) / (OPT_PTS - 1));
        if (picks.length === 0 || picks[picks.length - 1] !== k) picks.push(k);
      }
      for (const k of picks) { mLen[base + written] = frontLen[k]; mDist[base + written] = frontDist[k]; written++; }
    }
    for (let k = written; k < OPT_PTS; k++) mLen[base + k] = 0;
    prev[i] = head[h];
    head[h] = i;
  }
}

// Shortest-path DP over one block [bs, be). litCost/lenCost/distCost are the
// current bit-cost tables. Returns the parse as { syms, dsts, count } where
// syms[k] < 256 is a literal byte and syms[k] >= 256 is a match of length
// syms[k] - 256 with distance dsts[k]. Also returns the bit cost (without
// the block header and without the end-of-block symbol).
function dpParse(data, bs, be, mLen, mDist, litCost, lenCost, distCost) {
  const n = be - bs;
  const INF = 0x3fffffff;
  const cost = new Int32Array(n + 1).fill(INF);
  const choice = new Int16Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === INF) continue;
    const pos = bs + i;
    const lc = ci + litCost[data[pos]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choice[i + 1] = 0; }
    const rem = n - i;
    const base = pos * OPT_PTS;
    for (let k = 0; k < OPT_PTS; k++) {
      let L = mLen[base + k];
      if (L < 3) break;
      const D = mDist[base + k];
      if (L > rem) L = rem;
      const c = ci + lenCost[L] + distCost[D];
      const j = i + L;
      if (c < cost[j]) { cost[j] = c; choice[j] = L; choiceDist[j] = D; }
      if (k === 0) {
        // Also the option to stop the longest match at the previous
        // length-code boundary, so a new match can start sooner.
        const lo = LEN_BASE[LEN_CODE_OF[L]];
        const Lb = lo - 1;
        if (Lb >= 3 && Lb < L) {
          const cb = ci + lenCost[Lb] + distCost[D];
          const jb = i + Lb;
          if (cb < cost[jb]) { cost[jb] = cb; choice[jb] = Lb; choiceDist[jb] = D; }
        }
      }
    }
  }
  // Backtrack into symbol arrays.
  const syms = new Int32Array(n + 1);
  const dsts = new Int32Array(n + 1);
  let w = n + 1;
  let j = n;
  while (j > 0) {
    const L = choice[j];
    if (L === 0) {
      syms[--w] = data[bs + j - 1];
      dsts[w] = 0;
      j--;
    } else {
      syms[--w] = 256 + L;
      dsts[w] = choiceDist[j];
      j -= L;
    }
  }
  const count = n + 1 - w;
  return { syms: syms.subarray(w), dsts: dsts.subarray(w), count, bits: cost[n] };
}

// Symbol frequencies of a parse (lit/len 288, dist 32). End-of-block (256)
// is counted once by the caller.
function parseFreq(parse) {
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(32);
  const { syms, dsts, count } = parse;
  for (let k = 0; k < count; k++) {
    const s = syms[k];
    if (s < 256) litFreq[s]++;
    else {
      litFreq[257 + LEN_CODE_OF[s - 256]]++;
      distFreq[DIST_CODE_OF[dsts[k]]]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}
// Bit cost of a parse under given code lengths (excluding block header).
function parseBits(parse, litLen, distLen) {
  let bits = litLen[256];
  const { syms, dsts, count } = parse;
  for (let k = 0; k < count; k++) {
    const s = syms[k];
    if (s < 256) bits += litLen[s];
    else {
      const len = s - 256;
      bits += litLen[257 + LEN_CODE_OF[len]] + LEN_EXTRA_OF[len];
      const d = dsts[k];
      bits += distLen[DIST_CODE_OF[d]] + DIST_EXTRA_OF[d];
    }
  }
  return bits;
}

// ---------------------------------------------------------------- dynamic header
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
// RLE-encode a sequence of code lengths (0..15) into [symbol, extraBits, extraValue].
function rleLengths(seq) {
  const out = [];
  let i = 0;
  const n = seq.length;
  while (i < n) {
    const v = seq[i];
    let run = 1;
    while (i + run < n && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const c = Math.min(r, 138); out.push([18, 7, c - 11]); r -= c; }
      if (r >= 3) { out.push([17, 3, r - 3]); r = 0; }
      while (r-- > 0) out.push([0, 0, 0]);
    } else {
      out.push([v, 0, 0]);
      let r = run - 1;
      while (r >= 3) { const c = Math.min(r, 6); out.push([16, 2, c - 3]); r -= c; }
      while (r-- > 0) out.push([v, 0, 0]);
    }
    i += run;
  }
  return out;
}
// The dynamic block header for given lit/len and dist code lengths: trims,
// RLEs, builds the code-length code, and counts its bits (excluding the
// 3-bit block header).
function dynamicHeader(litLen, distLen) {
  let lastLit = 287;
  while (lastLit > 256 && litLen[lastLit] === 0) lastLit--;
  let lastDist = 31;
  while (lastDist > 0 && distLen[lastDist] === 0) lastDist--;
  const seq = [];
  for (let i = 0; i <= lastLit; i++) seq.push(litLen[i]);
  for (let i = 0; i <= lastDist; i++) seq.push(distLen[i]);
  const rle = rleLengths(seq);
  const clFreq = new Int32Array(19);
  for (const [s] of rle) clFreq[s]++;
  const clLen = buildLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 5 + 5 + 4 + hclen * 3;
  for (const [s, eb] of rle) bits += clLen[s] + eb;
  return { lastLit, lastDist, rle, clLen, hclen, bits };
}

// ---------------------------------------------------------------- block emission
function emitSymbols(w, parse, litCodes, litLen, distCodes, distLen) {
  const { syms, dsts, count } = parse;
  for (let k = 0; k < count; k++) {
    const s = syms[k];
    if (s < 256) w.writeCode(litCodes.rev[s], litLen[s]);
    else {
      const len = s - 256;
      const lc = LEN_CODE_OF[len];
      w.writeCode(litCodes.rev[257 + lc], litLen[257 + lc]);
      if (LEN_EXTRA_OF[len]) w.writeBits(len - LEN_BASE[lc], LEN_EXTRA_OF[len]);
      const d = dsts[k];
      const dc = DIST_CODE_OF[d];
      w.writeCode(distCodes.rev[dc], distLen[dc]);
      if (DIST_EXTRA_OF[d]) w.writeBits(d - DIST_BASE[dc], DIST_EXTRA_OF[d]);
    }
  }
  w.writeCode(litCodes.rev[256], litLen[256]);
}
function emitBlock(w, parse, isLast, useFixed, litLen, distLen, hdr, blockLen, data, bs) {
  w.writeBits(isLast ? 1 : 0, 1);
  if (parse === null) {
    // Stored block.
    w.writeBits(0, 2);
    w.alignByte();
    w.buf[w.pos++] = blockLen & 0xff;
    w.buf[w.pos++] = (blockLen >>> 8) & 0xff;
    w.buf[w.pos++] = ~blockLen & 0xff;
    w.buf[w.pos++] = (~blockLen >>> 8) & 0xff;
    w.buf.set(data.subarray(bs, bs + blockLen), w.pos);
    w.pos += blockLen;
    return;
  }
  if (useFixed) {
    w.writeBits(1, 2);
    emitSymbols(w, parse, FIXED_LIT, FIXED_LIT_LEN, FIXED_DIST, FIXED_DIST_LEN);
    return;
  }
  w.writeBits(2, 2);
  const h = hdr ?? dynamicHeader(litLen, distLen);
  w.writeBits(h.lastLit - 256, 5);
  w.writeBits(h.lastDist, 5);
  w.writeBits(h.hclen - 4, 4);
  const clCodes = canonicalCodes(h.clLen);
  for (let i = 0; i < h.hclen; i++) w.writeBits(h.clLen[CL_ORDER[i]], 3);
  for (const [s, eb, ev] of h.rle) {
    w.writeCode(clCodes.rev[s], h.clLen[s]);
    if (eb) w.writeBits(ev, eb);
  }
  const litCodes = canonicalCodes(litLen);
  const distCodes = canonicalCodes(distLen);
  emitSymbols(w, parse, litCodes, litLen, distCodes, distLen);
}

function zlibWrap(def, data) {
  const out = new Uint8Array(2 + def.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(def, 2);
  new DataView(out.buffer).setUint32(2 + def.length, adler32(data));
  return out;
}

// Emit a full DEFLATE stream from a per-block emission plan.
function emitAll(data, plans) {
  const w = new BitWriter(6 * data.length + 65536);
  for (const p of plans) {
    if (p.stored) emitBlock(w, null, p.isLast, false, null, null, null, p.blockLen, data, p.bs);
    else emitBlock(w, p.parse, p.isLast, p.useFixed, p.litLen, p.distLen, p.hdr, p.blockLen, data, p.bs);
  }
  return zlibWrap(w.finish(), data);
}
function validStream(stream, data) {
  try {
    const back = inflateSync(stream);
    if (back.length !== data.length) return false;
    for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) return false;
    return true;
  } catch { return false; }
}

// The optimal-parse DEFLATE encoder: a full zlib stream for `data`.
// Two emission plans are kept per block: the best parse found across the
// cost-model iterations, and the fixed-cost (iteration 0) parse. The best
// plan is emitted first; if that stream fails to round-trip (the
// dynamic-cost iterations occasionally produce a stream the decoder
// rejects on some images), it falls back to the fixed-cost plan instead of
// discarding the custom encoder entirely.
function deflateOptimal(data) {
  const n = data.length;
  if (n === 0) {
    const w = new BitWriter(8);
    w.writeBits(1, 1);
    w.writeBits(1, 2);
    w.writeCode(FIXED_LIT.rev[256], 7);
    return zlibWrap(w.finish(), data);
  }
  const mLen = new Int16Array(n * OPT_PTS);
  const mDist = new Uint16Array(n * OPT_PTS);
  findMatches(data, mLen, mDist);
  const fixedLenCost = new Int32Array(259);
  const fixedDistCost = new Int32Array(32769);
  for (let l = 3; l <= 258; l++) fixedLenCost[l] = FIXED_LIT_LEN[257 + LEN_CODE_OF[l]] + LEN_EXTRA_OF[l];
  for (let d = 1; d <= 32768; d++) fixedDistCost[d] = 5 + DIST_EXTRA_OF[d];
  const bestPlans = [];
  const zeroPlans = [];
  for (let bs = 0; bs < n; bs += OPT_BLOCK) {
    const be = Math.min(n, bs + OPT_BLOCK);
    const isLast = be === n;
    const blockLen = be - bs;
    let litCost = FIXED_LIT_LEN;
    let lenCost = fixedLenCost;
    let distCost = fixedDistCost;
    let best = null;
    let plan0 = null;
    for (let iter = 0; iter < MAX_ITER; iter++) {
      const parse = dpParse(data, bs, be, mLen, mDist, litCost, lenCost, distCost);
      const { litFreq, distFreq } = parseFreq(parse);
      let anyDist = false;
      for (let i = 0; i < 32; i++) if (distFreq[i] > 0) { anyDist = true; break; }
      if (!anyDist) { distFreq[0] = 1; distFreq[1] = 1; }
      const litLen = buildLengths(litFreq, 15);
      const distLen = buildLengths(distFreq, 15);
      const hdr = dynamicHeader(litLen, distLen);
      const dynBits = 3 + hdr.bits + parseBits(parse, litLen, distLen);
      const fixBits = 3 + parseBits(parse, FIXED_LIT_LEN, FIXED_DIST_LEN);
      const bits = Math.min(dynBits, fixBits);
      const useFixed = fixBits <= dynBits;
      const plan = { bits, parse, useFixed, litLen, distLen, hdr: useFixed ? null : hdr, bs, blockLen, isLast, stored: (blockLen + 5) * 8 + 7 < bits };
      if (iter === 0) plan0 = plan;
      if (best === null || bits < best.bits) {
        best = plan;
      } else break;
      litCost = litLen;
      lenCost = new Int32Array(259);
      distCost = new Int32Array(32769);
      for (let l = 3; l <= 258; l++) lenCost[l] = litLen[257 + LEN_CODE_OF[l]] + LEN_EXTRA_OF[l];
      for (let d = 1; d <= 32768; d++) distCost[d] = distLen[DIST_CODE_OF[d]] + DIST_EXTRA_OF[d];
    }
    bestPlans.push(best);
    zeroPlans.push(plan0);
  }
  const stream = emitAll(data, bestPlans);
  if (validStream(stream, data)) return stream;
  const stream0 = emitAll(data, zeroPlans);
  if (validStream(stream0, data)) return stream0;
  return stream; // encodeData falls back to zlib level 9 if this is unusable
}

// ---------------------------------------------------------------- main
// zlib level 9, default and filtered strategies, smallest wins.
function zlibOnly(data) {
  const a = deflateSync(data, { level: 9, memLevel: 9 });
  const b = deflateSync(data, { level: 9, memLevel: 9, strategy: constants.Z_FILTERED });
  return b.length < a.length ? b : a;
}

// Encode one candidate's filtered data: the smallest of zlib level 9
// (default and filtered strategies) and the optimal-parse encoder — the
// latter only when it validates (inflates back to exactly the input) and
// beats zlib. Never ships an unvalidated stream.
function encodeData(data) {
  let best = zlibOnly(data);
  try {
    const custom = deflateOptimal(data);
    if (custom.length < best.length) {
      const back = inflateSync(custom);
      let same = back.length === data.length;
      if (same) for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) { same = false; break; }
      if (same) best = custom;
    }
  } catch { /* keep zlib level 9 */ }
  return best;
}

// Compress one image: screen all forms/filters, brute-force the best form,
// re-encode the two best candidates (optimal-parse when it validates and
// wins, else zlib level 9), keep the smallest exact PNG.
function compressImage(rgba, width, height) {
  const cands = screenCandidates(rgba, width, height);
  const bestForm = cands[0].form;
  if (bestForm.filters.includes('brute')) cands.push(bruteCandidate(bestForm, width, height));
  cands.sort((a, b) => a.bytes - b.bytes);
  let bestFile = null;
  let bestBytes = Infinity;
  // The optimal-parse encoder is slow, so it runs only on the single best
  // screened candidate; the runner-up is encoded with zlib level 9 only.
  const top = cands[0];
  {
    const stream = encodeData(top.data);
    const file = pngOfForm(width, height, top.form, stream);
    if (file.length < bestBytes) { bestBytes = file.length; bestFile = file; }
  }
  for (const c of cands.slice(1, 2)) {
    const stream = zlibOnly(c.data);
    const file = pngOfForm(width, height, c.form, stream);
    if (file.length < bestBytes) { bestBytes = file.length; bestFile = file; }
  }
  return bestFile;
}

function main() {
  for (const id of readdirSync(INPUT_DIR).sort()) {
    const inFile = join(INPUT_DIR, id, 'image.png');
    let st = null;
    try { st = statSync(inFile); } catch { continue; }
    if (!st.isFile()) continue;
    const outDir = join(OUTPUT_DIR, id);
    mkdirSync(outDir, { recursive: true });
    const outFile = join(outDir, 'image.png');
    try {
      const img = decodePng(new Uint8Array(readFileSync(inFile)));
      writeFileSync(outFile, compressImage(img.rgba, img.width, img.height));
    } catch {
      // Never leave an instance unanswered: fall back to an exact copy.
      try { copyFileSync(inFile, outFile); } catch { /* leave it */ }
    }
  }
}
main();
