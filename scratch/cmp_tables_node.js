const fs = require('fs');
const path = require('path');
const D = process.argv[2] || '.';

function load(fn) {
  const out = new Map();
  const txt = fs.readFileSync(path.join(D, fn), 'utf8');
  for (const line of txt.split('\n')) {
    const m = line.trim().match(/^(f4tab|U4tab|I|C) (\d+)(?: (\d+))? = (-?\d+)$/);
    if (m) out.set(`${m[1]}|${+m[2]}|${m[3] === undefined ? -1 : +m[3]}`, +m[4]);
  }
  return out;
}

const L = load('lean_tables.txt');
const P = load('py_tables.txt');
console.log(`lean entries ${L.size}, py entries ${P.size}`);

console.log('\n== f4tab p (unordered) vs I p (ordered): expect 2*f4tab == I ==');
let okF = 0;
for (let p = 0; p <= 16; p++) {
  const f = L.get(`f4tab|${p}|-1`), i = P.get(`I|${p}|-1`);
  const same = 2 * f === i;
  if (same) okF++;
  console.log(`p=${String(p).padStart(2)} f4tab=${String(f).padStart(3)} 2*f4tab=${String(2 * f).padStart(3)} I=${String(i).padStart(3)} ${same ? 'OK' : '*** DIFF ***'}`);
}
console.log('f4tab vs I (2*f4tab==I): match %d / 17, mismatch %d', okF, 17 - okF);

console.log('\n== U4tab p q vs C p q ==');
let okU = 0, totU = 0; const bad = [];
for (let p = 0; p <= 16; p++) for (let q = 0; q <= 16; q++) {
  const u = L.get(`U4tab|${p}|${q}`), c = P.get(`C|${p}|${q}`);
  totU++;
  if (u === c) okU++; else bad.push([p, q, u, c]);
}
console.log(`U4tab vs C: match ${okU} / ${totU}, mismatch ${bad.length}`);
bad.slice(0, 40).forEach(b => console.log(`  MISMATCH p=${b[0]} q=${b[1]} lean=${b[2]} py=${b[3]}`));

const asym = [], asymC = [];
for (let p = 0; p <= 16; p++) for (let q = 0; q <= 16; q++) {
  if (L.get(`U4tab|${p}|${q}`) !== L.get(`U4tab|${q}|${p}`)) asym.push([p, q]);
  if (P.get(`C|${p}|${q}`) !== P.get(`C|${q}|${p}`)) asymC.push([p, q]);
}
console.log('\nU4tab asymmetric pairs:', asym.length, JSON.stringify(asym.slice(0, 10)));
console.log('C asymmetric pairs:', asymC.length, JSON.stringify(asymC.slice(0, 10)));

// 若 C 非对称，比较 U4tab vs max(C,C^T)
if (asymC.length) {
  const bad2 = [];
  for (let p = 0; p <= 16; p++) for (let q = 0; q <= 16; q++) {
    const u = L.get(`U4tab|${p}|${q}`);
    const mx = Math.max(P.get(`C|${p}|${q}`), P.get(`C|${q}|${p}`));
    if (u !== mx) bad2.push([p, q, u, mx]);
  }
  console.log('U4tab vs max(C[pq],C[qp]): mismatch', bad2.length, JSON.stringify(bad2.slice(0, 10)));
}
