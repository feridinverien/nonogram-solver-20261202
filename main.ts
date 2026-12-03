// Nonogram solver: exact line DP + constraint propagation + probing/backtracking.
// Deterministic: no wall clock, budgets are node counts derived from puzzle size.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// cell values: -1 unknown, 0 empty, 1 filled

// Precomputed automaton for one clue list. State = (block b, run r filled so
// far in block b). transE/transF give the next state index or -1.
function makeAutomaton(clues) {
  const k = clues.length;
  const index = new Map();
  const states = [];
  for (let b = 0; b <= k; b++) {
    const maxRun = b < k ? clues[b] : 0;
    for (let r = 0; r <= maxRun; r++) {
      index.set(b * 256 + r, states.length);
      states.push([b, r]);
    }
  }
  const S = states.length;
  const transE = new Int32Array(S).fill(-1);
  const transF = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let i = 0; i < S; i++) {
    const [b, r] = states[i];
    if (r === 0) transE[i] = index.get(b * 256);
    else if (b < k && r === clues[b]) transE[i] = index.get((b + 1) * 256);
    if (b < k && r < clues[b]) transF[i] = index.get(b * 256 + r + 1);
    if ((b === k && r === 0) || (k > 0 && b === k - 1 && r === clues[b])) accept[i] = 1;
  }
  return { S, transE, transF, accept, start: index.get(0) };
}

// Line DP over grid cells grid[off + i*stride], i in [0,n). Writes forced
// values into `forced` (length >= n). Returns false if infeasible.
function lineForced(grid, off, stride, n, auto, forced, scratch) {
  const { S, transE, transF, accept, start } = auto;
  const fwd = scratch.fwd;
  const bwd = scratch.bwd;
  fwd.fill(0, 0, (n + 1) * S);
  bwd.fill(0, 0, (n + 1) * S);
  fwd[start] = 1;
  for (let i = 0; i < n; i++) {
    const cur = grid[off + i * stride];
    const base = i * S;
    const next = (i + 1) * S;
    let any = 0;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (cur !== 1 && transE[s] >= 0) { fwd[next + transE[s]] = 1; any = 1; }
      if (cur !== 0 && transF[s] >= 0) { fwd[next + transF[s]] = 1; any = 1; }
    }
    if (!any) return false;
  }
  let anyAcc = 0;
  for (let s = 0; s < S; s++) {
    if (fwd[n * S + s] && accept[s]) { bwd[n * S + s] = 1; anyAcc = 1; }
  }
  if (!anyAcc) return false;
  for (let i = n - 1; i >= 0; i--) {
    const cur = grid[off + i * stride];
    const base = i * S;
    const next = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (cur !== 1 && transE[s] >= 0 && bwd[next + transE[s]]) { bwd[base + s] = 1; continue; }
      if (cur !== 0 && transF[s] >= 0 && bwd[next + transF[s]]) bwd[base + s] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    const cur = grid[off + i * stride];
    if (cur !== -1) { forced[i] = cur; continue; }
    const base = i * S;
    const next = (i + 1) * S;
    let canE = 0;
    let canF = 0;
    for (let s = 0; s < S; s++) {
      if (!bwd[base + s]) continue;
      if (transE[s] >= 0 && bwd[next + transE[s]]) canE = 1;
      if (transF[s] >= 0 && bwd[next + transF[s]]) canF = 1;
      if (canE && canF) break;
    }
    if (!canE && !canF) return false;
    forced[i] = canE && canF ? -1 : canF ? 1 : 0;
  }
  return true;
}

class Puzzle {
  constructor(w, h, rowClues, colClues) {
    this.w = w;
    this.h = h;
    this.rowAutos = rowClues.map(makeAutomaton);
    this.colAutos = colClues.map(makeAutomaton);
    const maxS = Math.max(...this.rowAutos.map((a) => a.S), ...this.colAutos.map((a) => a.S));
    const maxN = Math.max(w, h);
    this.scratch = { fwd: new Uint8Array((maxN + 1) * maxS), bwd: new Uint8Array((maxN + 1) * maxS) };
    this.forced = new Int8Array(maxN);
  }
  propagate(grid, dirtyRows, dirtyCols) {
    const { w, h } = this;
    const rowQ = [...dirtyRows];
    const colQ = [...dirtyCols];
    const inRow = new Uint8Array(h);
    const inCol = new Uint8Array(w);
    for (const r of rowQ) inRow[r] = 1;
    for (const c of colQ) inCol[c] = 1;
    while (rowQ.length || colQ.length) {
      while (rowQ.length) {
        const r = rowQ.pop();
        inRow[r] = 0;
        if (!lineForced(grid, r * w, 1, w, this.rowAutos[r], this.forced, this.scratch)) return false;
        for (let c = 0; c < w; c++) {
          if (this.forced[c] !== -1 && grid[r * w + c] === -1) {
            grid[r * w + c] = this.forced[c];
            if (!inCol[c]) { colQ.push(c); inCol[c] = 1; }
          }
        }
      }
      while (colQ.length) {
        const c = colQ.pop();
        inCol[c] = 0;
        if (!lineForced(grid, c, w, h, this.colAutos[c], this.forced, this.scratch)) return false;
        for (let r = 0; r < h; r++) {
          if (this.forced[r] !== -1 && grid[r * w + c] === -1) {
            grid[r * w + c] = this.forced[r];
            if (!inRow[r]) { rowQ.push(r); inRow[r] = 1; }
          }
        }
      }
    }
    return true;
  }
  allRows() { return [...Array(this.h).keys()]; }
  allCols() { return [...Array(this.w).keys()]; }
  unknowns(grid) {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) u++;
    return u;
  }
  pickCell(grid) {
    const { w, h } = this;
    let best = -1;
    let bestCount = Infinity;
    for (let r = 0; r < h; r++) {
      let cnt = 0;
      let first = -1;
      for (let c = 0; c < w; c++) if (grid[r * w + c] === -1) { cnt++; if (first < 0) first = r * w + c; }
      if (cnt >= 2 && cnt < bestCount) { bestCount = cnt; best = first; }
    }
    for (let c = 0; c < w; c++) {
      let cnt = 0;
      let first = -1;
      for (let r = 0; r < h; r++) if (grid[r * w + c] === -1) { cnt++; if (first < 0) first = r * w + c; }
      if (cnt >= 2 && cnt < bestCount) { bestCount = cnt; best = first; }
    }
    if (best >= 0) return best;
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return i;
    return -1;
  }
  // One probing sweep over candidate cells (unknowns in tightest lines first).
  // Returns false on contradiction; sets budget.progressed.
  probe(grid, budget) {
    const { w, h } = this;
    budget.progressed = false;
    const lines = [];
    for (let r = 0; r < h; r++) {
      let cnt = 0;
      for (let c = 0; c < w; c++) if (grid[r * w + c] === -1) cnt++;
      if (cnt >= 2) lines.push([cnt, 0, r]);
    }
    for (let c = 0; c < w; c++) {
      let cnt = 0;
      for (let r = 0; r < h; r++) if (grid[r * w + c] === -1) cnt++;
      if (cnt >= 2) lines.push([cnt, 1, c]);
    }
    lines.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
    const cand = [];
    const seen = new Uint8Array(w * h);
    for (const [, kind, idx] of lines) {
      if (cand.length >= 160) break;
      if (kind === 0) {
        for (let c = 0; c < w; c++) { const i = idx * w + c; if (grid[i] === -1 && !seen[i]) { seen[i] = 1; cand.push(i); } }
      } else {
        for (let r = 0; r < h; r++) { const i = r * w + idx; if (grid[i] === -1 && !seen[i]) { seen[i] = 1; cand.push(i); } }
      }
    }
    for (const i of cand) {
      if (budget.probes <= 0) break;
      if (grid[i] !== -1) continue;
      budget.probes--;
      const r = (i / w) | 0;
      const c = i % w;
      const results = [null, null];
      for (let vi = 0; vi < 2; vi++) {
        const g = Int8Array.from(grid);
        g[i] = vi === 0 ? 1 : 0;
        if (this.propagate(g, [r], [c])) results[vi] = g;
      }
      if (!results[0] && !results[1]) return false;
      if (!results[0] || !results[1]) {
        grid.set(results[0] ?? results[1]);
        budget.progressed = true;
        continue;
      }
      let merged = false;
      for (let j = 0; j < grid.length; j++) {
        if (grid[j] === -1 && results[0][j] !== -1 && results[0][j] === results[1][j]) {
          grid[j] = results[0][j];
          merged = true;
        }
      }
      if (merged) {
        if (!this.propagate(grid, this.allRows(), this.allCols())) return false;
        budget.progressed = true;
      }
    }
    return true;
  }
  solve() {
    const { w, h } = this;
    const area = w * h;
    // Budgets sized so the whole 10-puzzle set finishes well inside 60s even
    // when the large puzzles resist: small puzzles get deep search, large
    // ones get a bounded attempt and fall back to the partial grid.
    const budget = area <= 900
      ? { nodes: 60000, probes: 1200, progressed: false }
      : area <= 2600
        ? { nodes: 9000, probes: 700, progressed: false }
        : { nodes: 1200, probes: 260, progressed: false };
    const grid = new Int8Array(area).fill(-1);
    if (!this.propagate(grid, this.allRows(), this.allCols())) return grid;
    while (this.unknowns(grid) > 0 && budget.probes > 0) {
      if (!this.probe(grid, budget)) return grid;
      if (!budget.progressed) break;
    }
    const found = this.search(grid, budget, 0);
    return found ?? grid;
  }
  search(grid, budget, depth) {
    if (this.unknowns(grid) === 0) return grid;
    if (budget.nodes-- <= 0) return null;
    const i = this.pickCell(grid);
    if (i < 0) return grid;
    const r = (i / this.w) | 0;
    const c = i % this.w;
    for (const v of [1, 0]) {
      const g = Int8Array.from(grid);
      g[i] = v;
      if (!this.propagate(g, [r], [c])) continue;
      if (depth < 2 && budget.probes > 0 && this.unknowns(g) > 0) {
        const sub = { probes: Math.min(budget.probes, 80), progressed: false };
        const before = sub.probes;
        const ok = this.probe(g, sub);
        budget.probes -= before - sub.probes;
        if (!ok) continue;
      }
      const res = this.search(g, budget, depth + 1);
      if (res) return res;
      if (budget.nodes <= 0) return null;
    }
    return null;
  }
}

function parseClueLine(s) {
  const t = (s ?? '').trim();
  if (!t) return [];
  return t.split(/\s+/).map(Number).filter((x) => x > 0);
}

for (const id of readdirSync(IN_DIR).sort()) {
  const lines = readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8').split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let r = 0; r < h; r++) rowClues.push(parseClueLine(lines[1 + r]));
  for (let c = 0; c < w; c++) colClues.push(parseClueLine(lines[1 + h + c]));
  const grid = new Puzzle(w, h, rowClues, colClues).solve();
  const rows = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
}
