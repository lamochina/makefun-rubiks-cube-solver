// Rubik's Cube solver - make.fun entry (rubiks-cube-solver-01-run-20261206).
//
// Method: Kociemba two-phase search, implemented from scratch in plain
// JavaScript (no dependencies). Phase 1 brings the cube into the subgroup
// G1 = <U, D, R2, F2, L2, B2> guided by (slice, twist) and (slice, flip)
// pruning tables; phase 2 finishes inside G1 guided by (slicePerm, cornerPerm)
// and (slicePerm, U/D edgePerm) tables keyed with permutation parity. A single
// traversal keeps improving the incumbent solution, and the cube's inverse is
// searched as a second viewpoint. All pruning/move tables are generated at
// startup (~2 s). Search effort is budgeted in node counts, never wall time,
// so the two grading executions produce byte-identical output.

import { mkdir, readdir, readFile, writeFile } from 'node:fs/promises';
import { join } from 'node:path';

// Two-phase Rubik's Cube solver (Kociemba's algorithm), implemented from scratch.
//
// Cubies: corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB (0..7);
//         edges   UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR (0..11).
// A move number is face * 3 + power (face in U, R, F, D, L, B order; power 0 = quarter
// clockwise, 1 = half, 2 = quarter counter-clockwise), the half-turn metric.
//
// Phase 1 brings the cube into G1 = <U, D, R2, F2, L2, B2> (tracked by the twist, flip and
// FRtoBR coordinates); phase 2 solves inside G1 (corner permutation, U/D edge permutation,
// slice permutation, parity). The search is driven by node counts only, never the clock, so
// two runs of the same input produce byte-identical output.

const FACES = 'URFDLB';

// The six clockwise quarter turns as cubie permutations / orientation deltas.
// Applying move m to a cube c gives c' with c'.cp[i] = c.cp[m.cp[i]] and
// c'.co[i] = (c.co[m.cp[i]] + m.co[i]) % 3, likewise for edges with % 2.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** A cube in cubie form: plain object of four arrays. */
function solvedCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

const _tcp = new Array(8), _tco = new Array(8), _tep = new Array(12), _teo = new Array(12);
/** Multiplies cube c by one basic quarter turn b, in place, without allocating. */
function applyBasic(c, b) {
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; _tcp[i] = c.cp[j]; _tco[i] = (c.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; _tep[i] = c.ep[j]; _teo[i] = (c.eo[j] + b.eo[i]) % 2; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _tcp[i]; c.co[i] = _tco[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _tep[i]; c.eo[i] = _teo[i]; }
  return c;
}

/** Applies move number m (0..17) to cube c in place. */
function applyMove(c, m) {
  const b = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let t = 0; t < times; t++) applyBasic(c, b);
  return c;
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

/** Parses a 54-letter facelet string into a cubie cube, or null when it names no cube. */
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

/** The inverse of a cubie cube. */
function inverseCube(c) {
  const inv = solvedCube();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) inv.co[i] = (3 - c.co[inv.cp[i]]) % 3;
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) inv.eo[i] = c.eo[inv.ep[i]];
  return inv;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invertMove = (m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];
/** The solution of the inverse cube, turned back into a solution of the cube. */
const invertSolution = (sol) => sol.slice().reverse().map(invertMove);

// ---------------------------------------------------------------- coordinates

const Cnk = (n, k) => {
  if (k < 0 || n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

/** Lehmer rank of a permutation of 0..n-1 held in a[0..n-1]. */
function permRank(a, n) {
  let rank = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    rank += smaller * FACT[n - 1 - i];
  }
  return rank;
}
/** Inverse of permRank: writes the permutation of the given rank into a[0..n-1] (values offset by base). */
function permUnrank(rank, n, a, base) {
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    let d = (rank / FACT[n - 1 - i]) | 0;
    rank -= d * FACT[n - 1 - i];
    let k = -1;
    while (d >= 0) { k++; if (!used[k]) d--; }
    used[k] = true;
    a[i] = base + k;
  }
}

const twistGet = (c) => { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; };
function twistSet(c, v) {
  let parity = 0;
  for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; c.co[i] = o; parity += o; }
  c.co[7] = (3 - (parity % 3)) % 3;
}
const flipGet = (c) => { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; };
function flipSet(c, v) {
  let parity = 0;
  for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; c.eo[i] = o; parity += o; }
  c.eo[11] = (2 - (parity % 2)) % 2;
}
/** FRtoBR: 24 * (combination of the slice edges' positions) + (their permutation rank). */
function frToBrGet(c) {
  const pos = [];
  const seq = [];
  for (let j = 0; j < 12; j++) if (c.ep[j] >= 8) { pos.push(j); seq.push(c.ep[j] - 8); }
  let comb = 0;
  for (let i = 0; i < 4; i++) comb += Cnk(pos[i], i + 1);
  return comb * 24 + permRank(seq, 4);
}
function frToBrSet(c, idx) {
  const comb = (idx / 24) | 0;
  const perm = idx % 24;
  // unrank the combination: positions p0<p1<p2<p3 with comb = sum Cnk(p_i, i+1)
  const pos = [0, 0, 0, 0];
  let rem = comb;
  for (let i = 3; i >= 0; i--) {
    let p = i;
    while (Cnk(p + 1, i + 1) <= rem) p++;
    pos[i] = p;
    rem -= Cnk(p, i + 1);
  }
  const seq = [0, 0, 0, 0];
  permUnrank(perm, 4, seq, 0);
  const inSlice = new Array(12).fill(false);
  for (let i = 0; i < 4; i++) { c.ep[pos[i]] = 8 + seq[i]; inSlice[pos[i]] = true; }
  let next = 0;
  for (let j = 0; j < 12; j++) if (!inSlice[j]) c.ep[j] = next++;
}
const cornPermGet = (c) => permRank(c.cp, 8);
function cornPermSet(c, idx) { permUnrank(idx, 8, c.cp, 0); }
/** Permutation rank of the eight U/D edges; valid when they occupy positions 0..7. */
const udPermGet = (c) => permRank(c.ep, 8);
function udPermSet(c, idx) {
  permUnrank(idx, 8, c.ep, 0);
  for (let i = 8; i < 12; i++) c.ep[i] = i;
}
/** Permutation rank of the four slice edges; valid when they occupy positions 8..11. */
const slicePermGet = (c) => {
  const seq = [c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8];
  return permRank(seq, 4);
};
function slicePermSet(c, idx) {
  const seq = [0, 0, 0, 0];
  permUnrank(idx, 4, seq, 8);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = seq[i];
}

// ---------------------------------------------------------------- tables

const N_TWIST = 2187, N_FLIP = 2048, N_FR = 11880, N_SLICE = 495;
const N_CORN = 40320, N_UD = 40320, N_SLICE2 = 24;

/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2 (move numbers). */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

/** Does move m flip the permutation parity? (quarter turns do, half turns do not) */
const PARITY_FLIP = new Uint8Array(18);
for (let m = 0; m < 18; m++) PARITY_FLIP[m] = m % 3 === 1 ? 0 : 1;

/** Moves allowed after a move of face `last` (6 = start): no face twice running, and an
 *  opposite face only after the higher one of the pair (U D, R L, F B order). */
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) {
    if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  }
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));
/** NEXT2 as slots into MOVES2, for the phase-2 tables that are slot-indexed. */
const NEXT2S = NEXT2.map((arr) => Int8Array.from(Array.from(arr, (m) => MOVES2.indexOf(m))));

/** Edge/corner permutation arrays of the 18 moves: after move m, ep'[i] = ep[MOVE_EP[m][i]]. */
const MOVE_CP = [], MOVE_EP = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    const c = solvedCube();
    applyMove(c, f * 3 + p);
    // c is the move itself as a cube: c.cp[i] is where position i's cubie comes from.
    MOVE_CP.push(c.cp.slice());
    MOVE_EP.push(c.ep.slice());
  }
}

const T = {};
let tablesReady = false;

function moveTable(size, set, get) {
  const table = new Int32Array(size * 18);
  const cube = solvedCube();
  for (let i = 0; i < size; i++) {
    for (let f = 0; f < 6; f++) {
      set(cube, i);
      const b = BASIC[f];
      applyBasic(cube, b); table[i * 18 + f * 3] = get(cube);
      applyBasic(cube, b); table[i * 18 + f * 3 + 1] = get(cube);
      applyBasic(cube, b); table[i * 18 + f * 3 + 2] = get(cube);
    }
  }
  return table;
}

function pruningTable(size, moves, next, seed = 0) {
  // Breadth-first distances from the seed state (the coordinate system's goal).
  // Some indexed states can be unreachable (e.g. a permutation paired with the
  // wrong parity bit); those keep 255 and are never looked up, because every
  // state a real cube produces is reachable.
  const table = new Uint8Array(size).fill(255);
  table[seed] = 0;
  for (let depth = 0; ; depth++) {
    let added = 0;
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (let k = 0; k < moves.length; k++) {
        const j = next(i, moves[k], k);
        if (table[j] === 255) { table[j] = depth + 1; added++; }
      }
    }
    if (added === 0) return table;
  }
}

function initTables() {
  if (tablesReady) return;
  T.twist = moveTable(N_TWIST, (c, v) => { twistSet(c, v); }, (c) => twistGet(c));
  T.flip = moveTable(N_FLIP, (c, v) => { flipSet(c, v); }, (c) => flipGet(c));
  T.fr = moveTable(N_FR, (c, v) => { frToBrSet(c, v); }, (c) => frToBrGet(c));
  T.corn = moveTable(N_CORN, (c, v) => { cornPermSet(c, v); }, (c) => cornPermGet(c));
  // Phase-2-only move tables for the U/D edge permutation and the slice permutation,
  // indexed by slot into MOVES2.
  T.ud2 = new Int32Array(N_UD * 10);
  T.slice2 = new Int32Array(N_SLICE2 * 10);
  {
    const slotOfMove = new Int8Array(18).fill(-1);
    MOVES2.forEach((m, s) => { slotOfMove[m] = s; });
    const cube = solvedCube();
    const fill = (size, set, get, table) => {
      for (let i = 0; i < size; i++) {
        for (let f = 0; f < 6; f++) {
          set(cube, i);
          const b = BASIC[f];
          for (let k = 0; k < 3; k++) {
            applyBasic(cube, b);
            const s = slotOfMove[f * 3 + k];
            if (s >= 0) table[i * 10 + s] = get(cube);
          }
        }
      }
    };
    fill(N_UD, (c, v) => { udPermSet(c, v); }, (c) => udPermGet(c), T.ud2);
    fill(N_SLICE2, (c, v) => { slicePermSet(c, v); }, (c) => slicePermGet(c), T.slice2);
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  // The phase-1 goal is twist = flip = 0 with slice = N_SLICE - 1 (in this encoding the
  // solved slice position ranks last), so the BFS seed sits at index N_SLICE - 1.
  T.sliceTwist = pruningTable(N_SLICE * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.fr[slice * 24 * 18 + m] / 24) | 0);
  }, N_SLICE - 1);
  T.sliceFlip = pruningTable(N_SLICE * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.fr[slice * 24 * 18 + m] / 24) | 0);
  }, N_SLICE - 1);
  // Phase-2 pruning: index ((slicePerm * 40320) + perm) * 2 + parity.
  const idx2 = (slice, perm, parity) => (slice * 40320 + perm) * 2 + parity;
  T.sliceCorn = pruningTable(N_SLICE2 * N_CORN * 2, MOVES2, (i, m, s) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const perm = rest % N_CORN;
    const slice = (rest / N_CORN) | 0;
    return idx2(T.slice2[slice * 10 + s], T.corn[perm * 18 + m], parity ^ PARITY_FLIP[m]);
  });
  T.sliceUd = pruningTable(N_SLICE2 * N_UD * 2, MOVES2, (i, m, s) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const perm = rest % N_UD;
    const slice = (rest / N_UD) | 0;
    return idx2(T.slice2[slice * 10 + s], T.ud2[perm * 10 + s], parity ^ PARITY_FLIP[m]);
  });
  tablesReady = true;
}

// ---------------------------------------------------------------- search


const dist1 = (flip, twist, slice) =>
  Math.max(T.sliceFlip[flip * N_SLICE + slice], T.sliceTwist[twist * N_SLICE + slice]);
const dist2 = (corn, ud, slicePerm, parity) =>
  Math.max(
    T.sliceCorn[(slicePerm * N_CORN + corn) * 2 + parity],
    T.sliceUd[(slicePerm * N_UD + ud) * 2 + parity]);

/**
 * One two-phase traversal over `cube`: enumerates phase-1 prefixes by increasing depth
 * and, at each G1 leaf, tries to complete in phase 2 within the best length seen so far,
 * so a single pass keeps improving the incumbent solution. Spending is capped at
 * nodeCap nodes (counted, never timed). Returns { moves, spent, exhausted }: moves is
 * the shortest solution found (null when none fits maxLen), exhausted says the cap
 * stopped the pass (so a shorter solution is not ruled out).
 */
function searchImproving(cube, nodeCap, maxLen = 22) {
  initTables();
  const flip0 = flipGet(cube);
  const twist0 = twistGet(cube);
  const fr0 = frToBrGet(cube);
  const corn0 = cornPermGet(cube);
  let parity0 = 0;
  {
    // permutation parity of the corners (equals the edge parity on any real cube)
    const a = cube.cp;
    let inv = 0;
    for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (a[j] < a[i]) inv++;
    parity0 = inv % 2;
  }
  const ep0 = cube.ep.slice();

  const path = new Int8Array(64);
  let spent = 0;
  let stop = false;
  let best = null;
  let bestLen = maxLen + 1;

  function phase2(depth, togo, corn, ud, slicePerm, parity, last) {
    if (++spent > nodeCap) { stop = true; return false; }
    if (togo === 0) return corn === 0 && ud === 0 && slicePerm === 0;
    if (dist2(corn, ud, slicePerm, parity) > togo) return false;
    const next = NEXT2S[last];
    for (let k = 0; k < next.length; k++) {
      const s = next[k];
      const m = MOVES2[s];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.corn[corn * 18 + m], T.ud2[ud * 10 + s], T.slice2[slicePerm * 10 + s], parity ^ PARITY_FLIP[m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1, fr, corn, parity) {
    // Rebuild the edge permutation after the phase-1 path to read off the U/D edge perm.
    let ep = ep0;
    const scratch = new Array(12);
    for (let i = 0; i < d1; i++) {
      const perm = MOVE_EP[path[i]];
      for (let j = 0; j < 12; j++) scratch[j] = ep[perm[j]];
      ep = scratch.slice();
    }
    const ud = udPermGet({ ep });
    const slicePerm = fr % 24;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const lb2 = dist2(corn, ud, slicePerm, parity);
    for (let d2 = lb2; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, corn, ud, slicePerm, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, fr, corn, parity, last) {
    if (++spent > nodeCap) { stop = true; return; }
    if (togo === 0) {
      if (twist === 0 && flip === 0 && ((fr / 24) | 0) === N_SLICE - 1 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) {
        startPhase2(depth, fr, corn, parity);
      }
      return;
    }
    if (dist1(flip, twist, (fr / 24) | 0) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], T.fr[fr * 18 + m], T.corn[corn * 18 + m], parity ^ PARITY_FLIP[m], (m / 3) | 0);
      if (stop) return;
    }
  }

  const lb1 = dist1(flip0, twist0, (fr0 / 24) | 0);
  for (let d1 = lb1; d1 < bestLen && !stop; d1++) {
    phase1(0, d1, flip0, twist0, fr0, corn0, parity0, 6);
    if (bestLen <= lb1) break; // no solution can be shorter than the phase-1 bound
  }
  return { moves: best, spent, exhausted: stop };
}


/**
 * Full solve: one improving two-phase traversal of the cube and (when it can
 * still help) of its inverse, each within a deterministic node budget.
 * Returns the shortest move list found (never null for a valid cube in practice).
 */
function solve(cube, budgets = {}) {
  const capCube = budgets.capCube ?? 12_000_000;
  const capInv = budgets.capInv ?? 12_000_000;
  if (isSolved(cube)) return [];
  let best = searchImproving(cube, capCube, 22).moves;
  if (best === null) best = searchImproving(cube, capCube * 2, 24).moves; // two-phase always solves well within 24
  if (best === null || best.length > 14) {
    const invSol = searchImproving(inverseCube(cube), capInv, 22).moves;
    if (invSol !== null) {
      const mapped = invertSolution(invSol);
      if (best === null || mapped.length < best.length) best = mapped;
    }
  }
  return best;
}

// ---------------------------------------------------------------- main

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? process.argv[2] ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? process.argv[3] ?? '/output';

async function main() {
  initTables();
  let ids = [];
  try {
    ids = (await readdir(INPUT_DIR, { withFileTypes: true }))
      .filter((d) => d.isDirectory())
      .map((d) => d.name)
      .sort();
  } catch {
    return; // no input directory: nothing to do
  }
  await mkdir(OUTPUT_DIR, { recursive: true });
  for (const id of ids) {
    let facelets;
    try {
      facelets = (await readFile(join(INPUT_DIR, id, 'cube.txt'), 'utf8')).trim();
    } catch {
      continue;
    }
    if (!/^[URFDLB]{54}$/.test(facelets)) continue;
    const moves = solve(fromFacelets(facelets), { capCube: 12_000_000, capInv: 12_000_000 });
    const text = moves === null ? '' : moves.map(moveName).join(' ');
    await mkdir(join(OUTPUT_DIR, id), { recursive: true });
    await writeFile(join(OUTPUT_DIR, id, 'solution.txt'), text === '' ? '' : text + '\n', 'utf8');
  }
}

await main();
