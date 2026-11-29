// Rubik's cube solver for make.fun rubiks-cube-solver-01-run-20261129.
//
// Written from scratch for this competition: Herbert Kociemba's two-phase
// algorithm, implemented here with my own coordinates, move tables and
// pruning tables, and a node-count budget (never the clock) so two runs of
// the program write byte-identical answers.
//
// How it works:
//   Phase 1 drives the cube into the subgroup <U, D, R2, F2, L2, B2> —
//   corners and edges oriented, the four middle-slice edges back in the
//   slice — tracked by twist (3^7), flip (2^11) and slice (C(12,4))
//   coordinates, pruned by three tables built by breadth-first search.
//   Phase 2 solves inside the subgroup, tracked by corner permutation
//   (8!), the permutation of the eight U/D edges (8!) and the permutation
//   of the four slice edges (4!), pruned by two tables.
//   The search is iterative deepening on the phase-1 depth; every phase-1
//   solution is tried in phase 2, and the search keeps going for shorter
//   totals until its node budget is spent, so the answer is the shortest
//   solution the budget found, not merely the first one.
//
// Determinism: the search counts nodes, never reads the clock, the
// environment, or anything outside /input and /bot. The tables are built
// from the cube's geometry alone.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube

const FACES = 'URFDLB';

// Quarter turns, faces U R F D L B. Each entry is the cubie permutation
// and orientation change of one clockwise quarter turn, in the convention
// new[dest] = old[table[dest]] with the orientation added at dest.
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet indices of each corner / edge position in Kociemba's 54-letter
// string (faces U R F D L B, nine facelets each, read row by row).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// A cube state: four flat arrays.
function freshState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
// Applies move m (face * 3 + power: 0 quarter, 1 half, 2 counter-quarter)
// reading state a and writing state b. Used by the self-test only.

function quarterTurn(s, f, t) {
  const cp = CP[f], co = CO[f], ep = EP[f], eo = EO[f];
  const scp = s.cp, sco = s.co, sep = s.ep, seo = s.eo;
  for (let i = 0; i < 8; i++) {
    t.cp[i] = scp[cp[i]];
    t.co[i] = (sco[cp[i]] + co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    t.ep[i] = sep[ep[i]];
    t.eo[i] = (seo[ep[i]] + eo[i]) % 2;
  }
}

function moveName(m) {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}

/** The cube a facelet string names, or null when it names none. */
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = freshState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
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
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- combinatorics

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) {
    if (k < 0 || k > n) CNK[n][k] = 0;
    else if (k === 0 || k === n) CNK[n][k] = 1;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}

// Lehmer code of a permutation of 0..n-1.
function permIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx = idx * (n - i) + c;
  }
  return idx;
}
function permFromIndex(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = (idx / f) | 0;
    idx -= c * f;
    out[i] = avail.splice(c, 1)[0];
  }
  return out;
}

// ---------------------------------------------------------------- coordinates

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_SLICE_PERM = 24;
const N_CORN_PERM = 40320;
const N_EDGE_PERM = 40320;

function twistOf(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
function twistSet(st, idx) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    st.co[i] = idx % 3;
    sum += st.co[i];
    idx = (idx / 3) | 0;
  }
  st.co[7] = (3 - (sum % 3)) % 3;
}
function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
function flipSet(st, idx) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    st.eo[i] = idx % 2;
    sum += st.eo[i];
    idx = (idx / 2) | 0;
  }
  st.eo[11] = (2 - (sum % 2)) % 2;
}
// Positions of the four slice edges (ep values 8..11) among the 12 slots,
// ranked colexicographically with the slots counted from the D end, so the
// solved cube — slice edges in slots 8..11 — is index 0:
// C(q0,1)+C(q1,2)+C(q2,3)+C(q3,4) with q the reversed positions, ascending.
function slicePosOf(ep) {
  let idx = 0;
  let k = 1;
  for (let j = 11; j >= 0; j--) {
    if (ep[j] >= 8) {
      idx += CNK[11 - j][k];
      k++;
    }
  }
  return idx;
}
function slicePosSet(st, idx) {
  const pos = [];
  let rem = idx;
  for (let r = 4; r >= 1; r--) {
    let q = r - 1;
    while (CNK[q + 1][r] <= rem) q++;
    pos.push(11 - q);
    rem -= CNK[q][r];
  }
  pos.sort((a, b) => a - b);
  let sliceEdge = 8;
  let udEdge = 0;
  for (let j = 0; j < 12; j++) {
    if (pos.includes(j)) st.ep[j] = sliceEdge++;
    else st.ep[j] = udEdge++;
  }
}
// Order of the four slice edges in the slice slots (8..11), Lehmer-coded.
function slicePermOf(ep) {
  const p = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8];
  return permIndex(p, 4);
}
function slicePermSet(st, idx) {
  const p = permFromIndex(idx, 4, [0, 0, 0, 0]);
  for (let i = 0; i < 4; i++) st.ep[8 + i] = p[i] + 8;
}
function cornPermOf(cp) {
  return permIndex(cp, 8);
}
function cornPermSet(st, idx) {
  permFromIndex(idx, 8, st.cp);
}
function edgePermOf(ep) {
  return permIndex(ep.slice(0, 8), 8);
}
function edgePermSet(st, idx) {
  permFromIndex(idx, 8, st.ep);
}

// ---------------------------------------------------------------- tables

const ALL_MOVES = [];
for (let m = 0; m < 18; m++) ALL_MOVES.push(m);
// Phase 2's moves: U, U2, U', D, D2, D', R2, F2, L2, B2.
const MOVES2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const M2_INDEX = new Int8Array(18).fill(-1);
for (let i = 0; i < MOVES2.length; i++) M2_INDEX[MOVES2[i]] = i;
const IS_P2 = new Uint8Array(18);
for (const m of MOVES2) IS_P2[m] = 1;

// Moves allowed after a move of face `last` (6 = no previous move): never
// the same face twice running, and opposite faces only in the order
// U D, R L, F B (UD and DU are the same move pair, so keep one order).
function allowedMoves(moves, last) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (last !== 6 && (f === last || f === last - 3)) continue;
    out.push(m);
  }
  return out;
}
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  NEXT1.push(allowedMoves(ALL_MOVES, last));
  NEXT2.push(allowedMoves(MOVES2, last).map((m) => M2_INDEX[m]));
}

const T = {};

// A move table: for every value of a coordinate, the value after each move.
// set(state, index) puts the coordinate's index into a fresh identity cube;
// get(state) reads it back. The state is restored by completing each move
// to four quarter turns.
function buildMoveTable(size, moves, set, get) {
  const table = new Int32Array(size * moves.length);
  const w0 = freshState();
  const w1 = freshState();
  for (let i = 0; i < size; i++) {
    const st = freshState();
    set(st, i);
    let cur = st;
    for (let mi = 0; mi < moves.length; mi++) {
      const m = moves[mi];
      const f = (m / 3) | 0;
      const p = m % 3;
      for (let k = 0; k <= p; k++) {
        const nxt = cur === w0 ? w1 : w0;
        quarterTurn(cur, f, nxt);
        cur = nxt;
      }
      table[i * moves.length + mi] = get(cur);
      // Finish the remaining quarter turns: four in total is the identity,
      // so cur holds the set state again for the next move.
      for (let k = p + 1; k < 4; k++) {
        const nxt = cur === w0 ? w1 : w0;
        quarterTurn(cur, f, nxt);
        cur = nxt;
      }
    }
  }
  return table;
}

// Breadth-first pruning table over a coordinate product: dist[0] = 0 and
// dist[j] = 1 + min dist[i] over predecessors. next(i, move) gives the
// neighbour's index. Queue-based: each state is expanded once.
function buildPruning(size, moves, next) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const d = dist[i] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const j = next(i, moves[mi]);
      if (dist[j] === 255) {
        dist[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return dist;
}

function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(N_TWIST, ALL_MOVES, twistSet, (s) => twistOf(s.co));
  T.flip = buildMoveTable(N_FLIP, ALL_MOVES, flipSet, (s) => flipOf(s.eo));
  T.slice = buildMoveTable(N_SLICE, ALL_MOVES, slicePosSet, (s) => slicePosOf(s.ep));
  T.corn = buildMoveTable(N_CORN_PERM, ALL_MOVES, cornPermSet, (s) => cornPermOf(s.cp));
  T.edge = buildMoveTable(N_EDGE_PERM, ALL_MOVES, edgePermSet, (s) => edgePermOf(s.ep));
  T.slicePerm = buildMoveTable(N_SLICE_PERM, ALL_MOVES, slicePermSet, (s) => slicePermOf(s.ep));

  const { twist, flip, slice, corn, edge, slicePerm } = T;
  T.prTwistFlip = buildPruning(N_TWIST * N_FLIP, ALL_MOVES, (i, m) => {
    const tw = (i / N_FLIP) | 0;
    const fl = i % N_FLIP;
    return twist[tw * 18 + m] * N_FLIP + flip[fl * 18 + m];
  });
  T.prSliceFlip = buildPruning(N_SLICE * N_FLIP, ALL_MOVES, (i, m) => {
    const sl = (i / N_FLIP) | 0;
    const fl = i % N_FLIP;
    return slice[sl * 18 + m] * N_FLIP + flip[fl * 18 + m];
  });
  T.prSliceTwist = buildPruning(N_SLICE * N_TWIST, ALL_MOVES, (i, m) => {
    const sl = (i / N_TWIST) | 0;
    const tw = i % N_TWIST;
    return slice[sl * 18 + m] * N_TWIST + twist[tw * 18 + m];
  });
  T.prSliceCorn = buildPruning(N_SLICE_PERM * N_CORN_PERM, MOVES2, (i, m) => {
    const sp = (i / N_CORN_PERM) | 0;
    const cp = i % N_CORN_PERM;
    return slicePerm[sp * 18 + m] * N_CORN_PERM + corn[cp * 18 + m];
  });
  T.prSliceEdge = buildPruning(N_SLICE_PERM * N_EDGE_PERM, MOVES2, (i, m) => {
    const sp = (i / N_EDGE_PERM) | 0;
    const ep = i % N_EDGE_PERM;
    return slicePerm[sp * 18 + m] * N_EDGE_PERM + edge[ep * 18 + m];
  });
  T.ready = true;
}

// ---------------------------------------------------------------- search

/**
 * The shortest solution of `cube` found within `nodeBudget` search nodes
 * (and at most 22 moves). {moves} is an array of move numbers, or null.
 * With `first`, stops at the first solution found instead of improving.
 */
function solve(cube, nodeBudget, first = false) {
  initTables();
  const { twist, flip, slice, corn, edge, slicePerm } = T;
  const { prTwistFlip, prSliceFlip, prSliceTwist, prSliceCorn, prSliceEdge } = T;

  const twist0 = twistOf(cube.co);
  const flip0 = flipOf(cube.eo);
  const slice0 = slicePosOf(cube.ep);

  const path = new Int8Array(32);
  const MAX_LEN = 22;
  let best = null;
  let bestLen = MAX_LEN + 1;
  let spent = 0;
  let stop = false;

  const dist1 = (tw, fl, sl) => {
    const a = prTwistFlip[tw * N_FLIP + fl];
    const b = prSliceFlip[sl * N_FLIP + fl];
    const c = prSliceTwist[sl * N_TWIST + tw];
    return a > b ? (a > c ? a : c) : b > c ? b : c;
  };
  const dist2 = (cp, ep, sp) => {
    const a = prSliceCorn[sp * N_CORN_PERM + cp];
    const b = prSliceEdge[sp * N_EDGE_PERM + ep];
    return a > b ? a : b;
  };

  // Depth-first phase 2 from `depth`, `togo` moves left. True when solved.
  function phase2(depth, togo, cp, ep, sp, last) {
    if (++spent > nodeBudget) {
      stop = true;
      return false;
    }
    if (togo === 0) return cp === 0 && ep === 0 && sp === 0;
    if (dist2(cp, ep, sp) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const mi = next[k];
      const m = MOVES2[mi];
      path[depth] = m;
      if (
        phase2(
          depth + 1,
          togo - 1,
          corn[cp * 18 + m],
          edge[ep * 18 + m],
          slicePerm[sp * 18 + m],
          (m / 3) | 0,
        )
      ) {
        return true;
      }
      if (stop) return false;
    }
    return false;
  }

  // Scratch states for replaying a phase-1 solution on the cube.
  const repA = freshState();
  const repB = freshState();

  // Try phase 2 after the phase-1 solution in path[0..d1). The phase-2
  // coordinates (corner permutation, U/D edge permutation, slice
  // permutation) only mean anything once the cube is in the subgroup, so
  // they are read off the cube after replaying the phase-1 moves on it,
  // not tracked from the scramble.
  function startPhase2(d1) {
    repA.cp = cube.cp.slice();
    repA.co = cube.co.slice();
    repA.ep = cube.ep.slice();
    repA.eo = cube.eo.slice();
    let cur = repA;
    let nxt = repB;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      const f = (m / 3) | 0;
      const p = m % 3;
      for (let k = 0; k <= p; k++) {
        quarterTurn(cur, f, nxt);
        const t = cur;
        cur = nxt;
        nxt = t;
      }
    }
    const cp = cornPermOf(cur.cp);
    const ep = edgePermOf(cur.ep);
    const sp = slicePermOf(cur.ep);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(cp, ep, sp);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cp, ep, sp, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  // Depth-first phase 1 to `togo` moves left.
  function phase1(depth, togo, tw, fl, sl, last) {
    if (++spent > nodeBudget) {
      stop = true;
      return;
    }
    if (togo === 0) {
      if (tw === 0 && fl === 0 && sl === 0) {
        // A phase-1 solution ending in a phase-2 move is found again one
        // move shorter, with that move opening phase 2: skip it here.
        if (depth === 0 || !IS_P2[path[depth - 1]]) startPhase2(depth);
      }
      return;
    }
    if (dist1(tw, fl, sl) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(
        depth + 1,
        togo - 1,
        twist[tw * 18 + m],
        flip[fl * 18 + m],
        slice[sl * 18 + m],
        (m / 3) | 0,
      );
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) {
    phase1(0, d1, twist0, flip0, slice0, 6);
  }
  return { moves: best, nodes: Math.min(spent, nodeBudget) };
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Node budget per cube: the whole run is one wall budget of 60 seconds for
// ten cubes, so each cube gets the same fixed share. Counting nodes, never
// the clock, keeps two executions byte-identical.
const NODES_PER_CUBE = 40_000_000;

const ids = readdirSync(I).sort();
for (const id of ids) {
  const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  let { moves } = solve(cube, NODES_PER_CUBE);
  if (moves === null) {
    // Should not happen: a first solution of at most 22 moves is found
    // quickly. Kept as a guarantee that every instance is answered.
    ({ moves } = solve(cube, 5_000_000, true));
  }
  if (moves === null) throw new Error(`no solution found for ${id}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
