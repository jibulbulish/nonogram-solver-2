// Nonogram solver v1 — main.ts (entry untuk bounty nonogram-solver-01-run-20261202)
// Desain sendiri (bukan salinan baseline/kit):
//   - line solver DP forward/backward atas state (blok, run) dengan frontier
//     sparse -> sel yang terpaksa terisi / terpaksa kosong di tiap baris/kolom.
//   - propagasi antrean inkremental: hanya garis dari sel yang berubah yang
//     di-solve ulang.
//   - probing: pada garis dengan unknown paling sedikit, coba tiap sel dengan
//     kedua nilai + propagasi; bila satu nilai kontradiksi, lawannya terpaksa.
//   - DFS backtracking penuh: cabang pada sel dengan fraksi penempatan
//     terisi paling dekat 0,5 (dihitung dari DP hitung maju/mundur),
//     nilai mayoritas dicoba dulu.
//   - Deterministik penuh: tanpa jam, tanpa random, urutan tetap, budget
//     dihitung dari kerja (jumlah line-solve), bukan dari waktu — dua
//     eksekusi menulis byte yang identik.
// Hasil practice (2 Des 2026): 5/10 puzzle lolos (skor 500.000), baseline
// house line-guess 1.0.0 hanya 2/10 (200.000). Waktu total ~19 dtk lokal.
// Format: puzzle.txt "W H", lalu H baris clue baris, lalu W baris clue kolom.
//   clue "0" atau baris kosong = tanpa blok. Jawaban: solution.txt, H baris
//   berisi '#' / '.', newline tiap baris.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Sel: -1 unknown, 0 kosong, 1 terisi.
type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let i = 0; i < h!; i++) rows.push(clue(lines[1 + i]));
  for (let j = 0; j < w!; j++) cols.push(clue(lines[1 + h! + j]));
  return { w: w!, h: h!, rows, cols };
}

// ---- Line solver (sparse DP) ----------------------------------------------
// State (j, r): j = indeks blok yang sedang berjalan (0..k), r = panjang run
// yang sudah terisi di blok j (0 = di antara blok). State id = off[j] + r.
// Transisi per sel: kosong -> (j,0) bila r==0, (j+1,0) bila r==b[j],
// (k,0) -> (k,0); terisi -> (j,r+1) bila j<k dan r<b[j].
// State akhir: (k,0), atau (k-1, b[k-1]) bila blok terakhir berakhir tepat
// di sel terakhir.
class LineSolver {
  blocks: number[];
  n: number;
  k: number;
  off: Int32Array;
  nStates: number;
  emptyNext: Int32Array;
  fillNext: Int32Array;
  // Reverse edges: predEmpty[s] = states t dengan emptyNext[t] == s.
  predEmptyStart: Int32Array;
  predEmptyList: Int32Array;
  predFillStart: Int32Array;
  predFillList: Int32Array;
  // Scratch (dipakai ulang tiap solve).
  fwdList: Int32Array;
  fwdCount: Int32Array;
  fwdMark: Uint8Array;
  bwdList: Int32Array;
  bwdCount: Int32Array;
  bwdSet: Uint8Array;
  bwdMark: Uint8Array;
  // Scratch untuk sampling penempatan (hitung mundur, Float64).
  bcnt: Float64Array;
  // Hitung maju jumlah cara mencapai tiap state (untuk fraksi terisi).
  fcnt: Float64Array;
  // Fraksi terisi per sel (scratch).
  frac: Float64Array;

  constructor(blocks: number[], n: number) {
    this.blocks = blocks;
    this.n = n;
    this.k = blocks.length;
    const off = new Int32Array(this.k + 1);
    let s = 0;
    for (let j = 0; j < this.k; j++) { off[j] = s; s += blocks[j]! + 1; }
    off[this.k] = s;
    s += 1;
    this.off = off;
    this.nStates = s;
    this.emptyNext = new Int32Array(s).fill(-1);
    this.fillNext = new Int32Array(s).fill(-1);
    for (let j = 0; j < this.k; j++) {
      for (let r = 0; r <= blocks[j]!; r++) {
        const id = off[j] + r;
        if (r === 0) this.emptyNext[id] = off[j];
        else if (r === blocks[j]!) this.emptyNext[id] = off[j + 1];
        if (r < blocks[j]!) this.fillNext[id] = off[j] + r + 1;
      }
    }
    // State akhir (k,0): sel berikutnya harus kosong, state tetap.
    this.emptyNext[off[this.k]] = off[this.k];
    this.fillNext[off[this.k]] = -1;
    // Reverse edges.
    const buildPred = (next: Int32Array): [Int32Array, Int32Array] => {
      const cnt = new Int32Array(s + 1);
      for (let t = 0; t < s; t++) { const d = next[t]!; if (d >= 0) cnt[d + 1]++; }
      const start = new Int32Array(s + 1);
      for (let i = 0; i < s; i++) start[i + 1] = start[i]! + cnt[i + 1]!;
      const list = new Int32Array(start[s]!);
      const pos = start.slice();
      for (let t = 0; t < s; t++) { const d = next[t]!; if (d >= 0) list[pos[d]!++] = t; }
      return [start, list];
    };
    [this.predEmptyStart, this.predEmptyList] = buildPred(this.emptyNext);
    [this.predFillStart, this.predFillList] = buildPred(this.fillNext);
    this.fwdList = new Int32Array((n + 1) * s);
    this.fwdCount = new Int32Array(n + 1);
    this.fwdMark = new Uint8Array((n + 1) * s);
    this.bwdList = new Int32Array((n + 1) * s);
    this.bwdCount = new Int32Array(n + 1);
    this.bwdSet = new Uint8Array((n + 1) * s);
    this.bwdMark = new Uint8Array((n + 1) * s);
    this.bcnt = new Float64Array((n + 1) * s);
    this.fcnt = new Float64Array((n + 1) * s);
    this.frac = new Float64Array(n);
  }

  // Hitung mundur jumlah penyelesaian (completions) dari tiap state, dengan
  // menghormati sel yang sudah diketahui di `cells`. Return jumlah total
  // penempatan valid (0 bila garis mustahil). Dipakai untuk sampling.
  // Sekaligus menghitung hitung maju (fcnt) untuk fraksi terisi.
  prepareSample(cells: Int8Array): number {
    const { n, nStates, off, emptyNext, fillNext, bcnt, fcnt } = this;
    bcnt.fill(0);
    const accept = off[this.k];
    bcnt[n * nStates + accept] = 1;
    if (this.k > 0) {
      const accept2 = off[this.k - 1] + this.blocks[this.k - 1]!;
      if (accept2 !== accept) bcnt[n * nStates + accept2] = 1;
    }
    for (let i = n - 1; i >= 0; i--) {
      const v = cells[i]!;
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      for (let st = 0; st < nStates; st++) {
        let sum = 0;
        if (v !== 1) {
          const e = emptyNext[st]!;
          if (e >= 0) sum += bcnt[nbase + e]!;
        }
        if (v !== 0) {
          const f = fillNext[st]!;
          if (f >= 0) sum += bcnt[nbase + f]!;
        }
        bcnt[base + st] = sum;
      }
    }
    // Hitung maju.
    fcnt.fill(0);
    fcnt[off[0]] = 1;
    for (let i = 0; i < n; i++) {
      const v = cells[i]!;
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      for (let st = 0; st < nStates; st++) {
        const w = fcnt[base + st]!;
        if (w === 0) continue;
        if (v !== 1) {
          const e = emptyNext[st]!;
          if (e >= 0) fcnt[nbase + e] += w;
        }
        if (v !== 0) {
          const f = fillNext[st]!;
          if (f >= 0) fcnt[nbase + f] += w;
        }
      }
    }
    return bcnt[off[0]];
  }

  // Fraksi penempatan valid di mana sel i terisi (0..1); -1 bila sel sudah
  // diketahui. Harus dipanggil setelah prepareSample pada `cells` yang sama.
  // Return fraksi lewat `this.frac`.
  fillFractions(cells: Int8Array): Float64Array {
    const { n, nStates, off, fillNext, bcnt, fcnt, frac } = this;
    const total = bcnt[off[0]];
    for (let i = 0; i < n; i++) {
      if (cells[i]! !== -1) { frac[i] = -1; continue; }
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      let wF = 0;
      for (let st = 0; st < nStates; st++) {
        const fw = fcnt[base + st]!;
        if (fw === 0) continue;
        const f = fillNext[st]!;
        if (f >= 0) wF += fw * bcnt[nbase + f]!;
      }
      frac[i] = total > 0 ? wF / total : 0.5;
    }
    return frac;
  }

  // cells: Int8Array panjang n (-1/0/1). Return: 0 = tidak berubah,
  // 1 = berubah, 2 = solved, -1 = kontradiksi.
  solve(cells: Int8Array): number {
    const { n, nStates, off, emptyNext, fillNext } = this;
    const accept = off[this.k];
    const accept2 = this.k > 0 ? off[this.k - 1] + this.blocks[this.k - 1]! : -1;
    // Forward (sparse).
    this.fwdCount.fill(0);
    this.fwdMark.fill(0);
    this.fwdList[0] = off[0];
    this.fwdCount[0] = 1;
    this.fwdMark[off[0]] = 1;
    for (let i = 0; i < n; i++) {
      const v = cells[i]!;
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      let cnt = 0;
      for (let t = 0; t < this.fwdCount[i]!; t++) {
        const st = this.fwdList[base + t]!;
        if (v !== 1) {
          const e = emptyNext[st]!;
          if (e >= 0 && !this.fwdMark[nbase + e]) {
            this.fwdMark[nbase + e] = 1;
            this.fwdList[nbase + cnt++] = e;
          }
        }
        if (v !== 0) {
          const f = fillNext[st]!;
          if (f >= 0 && !this.fwdMark[nbase + f]) {
            this.fwdMark[nbase + f] = 1;
            this.fwdList[nbase + cnt++] = f;
          }
        }
      }
      this.fwdCount[i + 1] = cnt;
    }
    const lastBase = n * nStates;
    if (!this.fwdMark[lastBase + accept] && (accept2 < 0 || !this.fwdMark[lastBase + accept2])) return -1;
    // Backward (sparse, lewat reverse edges).
    this.bwdCount.fill(0);
    this.bwdSet.fill(0);
    this.bwdMark.fill(0);
    let bcnt = 0;
    this.bwdList[lastBase + bcnt++] = accept;
    this.bwdSet[lastBase + accept] = 1;
    this.bwdMark[lastBase + accept] = 1;
    if (accept2 >= 0 && accept2 !== accept) {
      this.bwdList[lastBase + bcnt++] = accept2;
      this.bwdSet[lastBase + accept2] = 1;
      this.bwdMark[lastBase + accept2] = 1;
    }
    this.bwdCount[n] = bcnt;
    for (let i = n - 1; i >= 0; i--) {
      const v = cells[i]!;
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      let cnt = 0;
      for (let t = 0; t < this.bwdCount[i + 1]!; t++) {
        const s2 = this.bwdList[nbase + t]!;
        if (v !== 1) {
          for (let p = this.predEmptyStart[s2]!; p < this.predEmptyStart[s2 + 1]!; p++) {
            const st = this.predEmptyList[p]!;
            if (!this.bwdMark[base + st]) {
              this.bwdMark[base + st] = 1;
              this.bwdSet[base + st] = 1;
              this.bwdList[base + cnt++] = st;
            }
          }
        }
        if (v !== 0) {
          for (let p = this.predFillStart[s2]!; p < this.predFillStart[s2 + 1]!; p++) {
            const st = this.predFillList[p]!;
            if (!this.bwdMark[base + st]) {
              this.bwdMark[base + st] = 1;
              this.bwdSet[base + st] = 1;
              this.bwdList[base + cnt++] = st;
            }
          }
        }
      }
      this.bwdCount[i] = cnt;
    }
    // Deduksi per sel unknown.
    let changed = 0;
    let allKnown = true;
    for (let i = 0; i < n; i++) {
      if (cells[i]! !== -1) continue;
      allKnown = false;
      const base = i * nStates;
      const nbase = (i + 1) * nStates;
      let canEmpty = false;
      let canFill = false;
      for (let t = 0; t < this.fwdCount[i]!; t++) {
        const st = this.fwdList[base + t]!;
        const e = emptyNext[st]!;
        if (e >= 0 && this.bwdSet[nbase + e]) canEmpty = true;
        const f = fillNext[st]!;
        if (f >= 0 && this.bwdSet[nbase + f]) canFill = true;
        if (canEmpty && canFill) break;
      }
      if (!canEmpty && !canFill) return -1;
      if (canEmpty === canFill) continue;
      cells[i] = canFill ? 1 : 0;
      changed++;
    }
    if (changed === 0) return allKnown ? 2 : 0;
    return 1;
  }
}

// ---- Solver satu puzzle ---------------------------------------------------
class Solver {
  p: Puzzle;
  grid: Int8Array; // h*w, -1/0/1
  rowSolvers: LineSolver[];
  colSolvers: LineSolver[];
  lineBuf: Int8Array;
  work = 0; // jumlah line-solve (budget kerja)
  maxWork: number;
  nodes = 0;
  unknown: number;

  constructor(p: Puzzle, maxWork: number) {
    this.p = p;
    this.maxWork = maxWork;
    this.grid = new Int8Array(p.w * p.h).fill(-1);
    this.unknown = p.w * p.h;
    this.rowSolvers = p.rows.map((b) => new LineSolver(b, p.w));
    this.colSolvers = p.cols.map((b) => new LineSolver(b, p.h));
    this.lineBuf = new Int8Array(Math.max(p.w, p.h));
  }

  // Return [kode solve, indeks sel yang berubah dari unknown -> diketahui].
  solveRow(r: number): [number, number[]] {
    const { w } = this.p;
    const base = r * w;
    for (let i = 0; i < w; i++) this.lineBuf[i] = this.grid[base + i]!;
    const res = this.rowSolvers[r]!.solve(this.lineBuf.subarray(0, w));
    this.work++;
    const changed: number[] = [];
    if (res === 1) {
      for (let i = 0; i < w; i++) {
        if (this.grid[base + i] === -1 && this.lineBuf[i] !== -1) { this.unknown--; changed.push(i); }
        this.grid[base + i] = this.lineBuf[i]!;
      }
    }
    return [res, changed];
  }

  solveCol(c: number): [number, number[]] {
    const { w, h } = this.p;
    for (let i = 0; i < h; i++) this.lineBuf[i] = this.grid[i * w + c]!;
    const res = this.colSolvers[c]!.solve(this.lineBuf.subarray(0, h));
    this.work++;
    const changed: number[] = [];
    if (res === 1) {
      for (let i = 0; i < h; i++) {
        if (this.grid[i * w + c] === -1 && this.lineBuf[i] !== -1) { this.unknown--; changed.push(i); }
        this.grid[i * w + c] = this.lineBuf[i]!;
      }
    }
    return [res, changed];
  }

  // Propagasi dari garis-garis awal `seed` sampai titik tetap.
  // Return 'solved' | 'stuck' | 'contradiction'.
  propagate(seed: number[]): string {
    const { w, h } = this.p;
    const q: number[] = seed.slice();
    const inQ = new Uint8Array(h + w);
    for (const li of q) inQ[li] = 1;
    let head = 0;
    while (head < q.length) {
      const li = q[head++]!;
      inQ[li] = 0;
      let res: number;
      let changed: number[];
      if (li < h) {
        [res, changed] = this.solveRow(li);
        if (res === -1) return 'contradiction';
        // Hanya kolom dari sel yang berubah yang perlu di-solve ulang.
        for (const c of changed) {
          const ci = h + c;
          if (!inQ[ci]) { q.push(ci); inQ[ci] = 1; }
        }
      } else {
        const c = li - h;
        [res, changed] = this.solveCol(c);
        if (res === -1) return 'contradiction';
        for (const r of changed) {
          if (!inQ[r]) { q.push(r); inQ[r] = 1; }
        }
      }
      if (this.work > this.maxWork) return 'budget';
    }
    return this.unknown === 0 ? 'solved' : 'stuck';
  }

  // Probing (ala pbnsolve / LalaFrogKK): pada garis dengan unknown paling
  // sedikit, coba tiap sel unknown dengan kedua nilai + propagasi; bila satu
  // nilai kontradiksi, nilai lawannya terpaksa. Return status + garis awal
  // untuk propagasi ulang bila ada sel yang terpaksa.
  probe(): { status: string; seed: number[] } {
    const { w, h } = this.p;
    const [isRow, idx] = this.pickLine();
    if (idx < 0) return { status: 'stuck', seed: [] };
    // Kumpulkan sel unknown pada garis terpilih, urut tetap.
    const cells: [number, number, number][] = []; // [cell, row, col]
    if (isRow) {
      const base = idx * w;
      for (let i = 0; i < w; i++) {
        if (this.grid[base + i] === -1) cells.push([base + i, idx, i]);
      }
    } else {
      for (let r = 0; r < h; r++) {
        if (this.grid[r * w + idx] === -1) cells.push([r * w + idx, r, idx]);
      }
    }
    for (const [cell, r, c] of cells) {
      for (const v of [1, 0]) {
        const saved = this.grid.slice();
        const savedUnknown = this.unknown;
        this.grid[cell] = v;
        this.unknown--;
        const st = this.propagate([r, h + c]);
        if (st === 'solved') return { status: 'solved', seed: [] };
        if (st === 'budget') { this.grid.set(saved); this.unknown = savedUnknown; return { status: 'budget', seed: [] }; }
        if (st === 'contradiction') {
          // Nilai v mustahil -> sel terpaksa 1-v.
          this.grid.set(saved);
          this.unknown = savedUnknown;
          this.grid[cell] = 1 - v;
          this.unknown--;
          return { status: 'changed', seed: [r, h + c] };
        }
        this.grid.set(saved);
        this.unknown = savedUnknown;
      }
      if (this.work > this.maxWork) return { status: 'budget', seed: [] };
    }
    return { status: 'stuck', seed: [] };
  }

  pickLine(): [boolean, number, number] {
    const { w, h } = this.p;
    let bestUnknown = Infinity;
    let bestIsRow = true;
    let bestIdx = -1;
    for (let r = 0; r < h; r++) {
      let u = 0;
      const base = r * w;
      for (let i = 0; i < w; i++) if (this.grid[base + i] === -1) u++;
      if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIsRow = true; bestIdx = r; }
    }
    for (let c = 0; c < w; c++) {
      let u = 0;
      for (let r = 0; r < h; r++) if (this.grid[r * w + c] === -1) u++;
      if (u > 0 && u < bestUnknown) { bestUnknown = u; bestIsRow = false; bestIdx = c; }
    }
    return [bestIsRow, bestIdx, bestUnknown];
  }

  dfs(seed: number[]): boolean {
    this.nodes++;
    // Loop inferensi: propagasi garis + probing sampai buntu.
    let curSeed = seed;
    for (;;) {
      const st = this.propagate(curSeed);
      if (st === 'solved') return true;
      if (st === 'contradiction' || st === 'budget') return false;
      const pr = this.probe();
      if (pr.status === 'solved') return true;
      if (pr.status === 'contradiction' || pr.status === 'budget') return false;
      if (pr.status === 'changed') { curSeed = pr.seed; continue; }
      break; // probing juga buntu -> cabang
    }
    if (this.work > this.maxWork) return false;
    const [isRow, idx] = this.pickLine();
    const { w, h } = this.p;
    // Pilih sel cabang dari garis terpilih berdasarkan fraksi penempatan:
    // sel dengan fraksi terisi paling dekat 0,5 (paling informatif), dan coba
    // nilai mayoritas dulu.
    const ls = isRow ? this.rowSolvers[idx]! : this.colSolvers[idx]!;
    const len = isRow ? w : h;
    for (let i = 0; i < len; i++) this.lineBuf[i] = isRow ? this.grid[idx * w + i]! : this.grid[i * w + idx]!;
    const total = ls.prepareSample(this.lineBuf.subarray(0, len));
    if (total <= 0) return false;
    const frac = ls.fillFractions(this.lineBuf.subarray(0, len));
    let bestI = -1;
    let bestDist = Infinity;
    for (let i = 0; i < len; i++) {
      const f = frac[i]!;
      if (f < 0) continue;
      const d = Math.abs(f - 0.5);
      if (d < bestDist) { bestDist = d; bestI = i; }
    }
    if (bestI < 0) return false;
    const cell = isRow ? idx * w + bestI : bestI * w + idx;
    const cellRow = isRow ? idx : bestI;
    const cellCol = isRow ? bestI : idx;
    const order = frac[bestI]! >= 0.5 ? [1, 0] : [0, 1];
    const saved = this.grid.slice();
    const savedUnknown = this.unknown;
    for (const v of order) {
      this.grid.set(saved);
      this.unknown = savedUnknown;
      this.grid[cell] = v;
      this.unknown--;
      if (this.dfs([cellRow, h + cellCol])) return true;
      if (this.work > this.maxWork) { this.grid.set(saved); this.unknown = savedUnknown; return false; }
    }
    this.grid.set(saved);
    this.unknown = savedUnknown;
    return false;
  }

  solve(): boolean {
    const { w, h } = this.p;
    const all: number[] = [];
    for (let i = 0; i < h + w; i++) all.push(i);
    return this.dfs(all);
  }

  text(): string {
    const { w, h } = this.p;
    const out: string[] = [];
    for (let r = 0; r < h; r++) {
      let s = '';
      for (let c = 0; c < w; c++) s += this.grid[r * w + c] === 1 ? '#' : '.';
      out.push(s);
    }
    return out.join('\n') + '\n';
  }
}

// ---- main ------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Budget kerja per set (10 puzzle): 500.000 line-solve, dibagi dinamis —
// puzzle kecil (yang selesai murah) menyisakan budget untuk puzzle besar.
// Tanpa jam, jadi deterministik.
const WORK_PER_SET = 500000;
const WORK_PER_PUZZLE_CAP = 100000;
const ids = readdirSync(I).sort();
let remaining = WORK_PER_SET;
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle, Math.min(WORK_PER_PUZZLE_CAP, remaining));
  const ok = solver.solve();
  remaining -= solver.work;
  if (remaining < 0) remaining = 0;
  if (process.env.NONO_STATS) {
    console.error(`${id}: solved=${ok} nodes=${solver.nodes} work=${solver.work} unknown=${solver.unknown}`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solver.text());
}
