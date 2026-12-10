/**
 * sudoku-engine.js
 * Pure logic layer: grid generation and solving. No DOM access here.
 *
 * Strategy:
 *   1. Build a complete valid grid with randomized backtracking.
 *   2. Blank cells one by one in random order; keep a removal only when the
 *      resulting puzzle still has exactly ONE solution (guarantees uniqueness).
 *   3. Stop once the requested difficulty's clue target is reached.
 *
 * The solver uses bitmasks for rows / columns / boxes and always branches on the
 * cell with the fewest candidates (MRV heuristic), which keeps the uniqueness
 * checks fast enough to run synchronously in the browser.
 */
(function (global) {
  'use strict';

  /** Bits 1..9 set -> 0b1111111110 */
  const ALL_DIGITS = 0x3fe;

  /** bit -> digit lookup, e.g. BIT_TO_DIGIT[1 << 7] === 7 */
  const BIT_TO_DIGIT = new Array(1 << 10);
  for (let d = 1; d <= 9; d++) BIT_TO_DIGIT[1 << d] = d;

  /**
   * `clues` = target number of given cells; carving stops once it is reached.
   * `attempts` = how many full carve runs to try, keeping the one with fewest clues.
   * A single greedy carve pass rarely goes below ~24 clues, so the two hardest
   * levels retry from a fresh random grid and keep the best result.
   */
  /** The 27 units: 9 rows, 9 columns, 9 boxes. */
  const UNITS = (function () {
    const list = [];
    for (let r = 0; r < 9; r++) list.push(Array.from({ length: 9 }, function (_, c) { return r * 9 + c; }));
    for (let c = 0; c < 9; c++) list.push(Array.from({ length: 9 }, function (_, r) { return r * 9 + c; }));
    for (let b = 0; b < 9; b++) {
      const br = ((b / 3) | 0) * 3;
      const bc = (b % 3) * 3;
      const unit = [];
      for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) unit.push((br + r) * 9 + bc + c);
      list.push(unit);
    }
    return list;
  }());

  const PEERS = (function () {
    const list = [];
    for (let i = 0; i < 81; i++) {
      const row = (i / 9) | 0;
      const col = i % 9;
      const peers = [];
      for (let j = 0; j < 81; j++) {
        if (j === i) continue;
        const r = (j / 9) | 0;
        const c = j % 9;
        const sameBox = ((r / 3) | 0) === ((row / 3) | 0) && ((c / 3) | 0) === ((col / 3) | 0);
        if (r === row || c === col || sameBox) peers.push(j);
      }
      list.push(peers);
    }
    return list;
  }());

  const DIFFICULTIES = {
    easy:    { clues: 45, label: 'Easy',    attempts: 1 },
    medium:  { clues: 36, label: 'Medium',  attempts: 1 },
    hard:    { clues: 30, label: 'Hard',    attempts: 1 },
    // `level` = hardest technique the puzzle must require (see grade()).
    // expert uses level 1 purely as a fairness filter: reject puzzles that
    // cannot be cracked by logic, because guessing is punished with mistakes.
    expert:  { clues: 26, label: 'Expert',  level: 1, attempts: 200, budgetMs: 200 },
    master:  { clues: 26, label: 'Master',  level: 6, attempts: 250, budgetMs: 350 },
    extreme: { clues: 25, label: 'Extreme', level: 7, attempts: 700, budgetMs: 600 }
  };

  function boxIndexOf(row, col) {
    return ((row / 3) | 0) * 3 + ((col / 3) | 0);
  }

  function popcount(mask) {
    let n = 0;
    while (mask) {
      mask &= mask - 1;
      n++;
    }
    return n;
  }

  /** Fisher-Yates, in place. */
  function shuffle(arr, rand) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = (rand() * (i + 1)) | 0;
      const tmp = arr[i];
      arr[i] = arr[j];
      arr[j] = tmp;
    }
    return arr;
  }

  /**
   * Build row/column/box usage masks for a partially filled grid.
   * @returns masks object, or null when the grid already violates the rules.
   */
  function buildMasks(cells) {
    const rows = new Array(9).fill(0);
    const cols = new Array(9).fill(0);
    const boxes = new Array(9).fill(0);

    for (let i = 0; i < 81; i++) {
      const v = cells[i];
      if (!v) continue;
      const bit = 1 << v;
      const row = (i / 9) | 0;
      const col = i % 9;
      const box = boxIndexOf(row, col);

      // duplicates in the given digits -> invalid start position
      if ((rows[row] & bit) || (cols[col] & bit) || (boxes[box] & bit)) return null;

      rows[row] |= bit;
      cols[col] |= bit;
      boxes[box] |= bit;
    }
    return { rows: rows, cols: cols, boxes: boxes };
  }

  /** Pick the empty cell with the fewest available candidates. -1 when solved. */
  function pickCell(cells, masks) {
    let bestIndex = -1;
    let bestMask = 0;
    let bestCount = 10;

    for (let i = 0; i < 81; i++) {
      if (cells[i]) continue;
      const row = (i / 9) | 0;
      const col = i % 9;
      const box = boxIndexOf(row, col);
      const mask = ~(masks.rows[row] | masks.cols[col] | masks.boxes[box]) & ALL_DIGITS;
      const count = popcount(mask);

      if (count === 0) return { index: -2, mask: 0 }; // dead end
      if (count < bestCount) {
        bestCount = count;
        bestIndex = i;
        bestMask = mask;
        if (count === 1) break;
      }
    }
    return { index: bestIndex, mask: bestMask };
  }

  /** Fill an empty grid into a complete, random, valid solution. */
  function fillRandom(rand) {
    const cells = new Array(81).fill(0);
    const masks = buildMasks(cells);
    if (!masks) return null;

    function recurse() {
      const pick = pickCell(cells, masks);
      if (pick.index === -1) return true;          // solved
      if (pick.index === -2) return false;         // no candidates -> backtrack

      const row = (pick.index / 9) | 0;
      const col = pick.index % 9;
      const box = boxIndexOf(row, col);

      const bits = [];
      let m = pick.mask;
      while (m) {
        const bit = m & -m;
        bits.push(bit);
        m ^= bit;
      }
      shuffle(bits, rand);

      for (let k = 0; k < bits.length; k++) {
        const bit = bits[k];
        cells[pick.index] = BIT_TO_DIGIT[bit];
        masks.rows[row] |= bit;
        masks.cols[col] |= bit;
        masks.boxes[box] |= bit;

        if (recurse()) return true;

        masks.rows[row] &= ~bit;
        masks.cols[col] &= ~bit;
        masks.boxes[box] &= ~bit;
        cells[pick.index] = 0;
      }
      return false;
    }

    return recurse() ? cells : null;
  }

  /**
   * Count solutions of a puzzle, stopping once `limit` is reached.
   * @returns { count: number, solution: number[]|null }
   */
  function countSolutions(grid, limit) {
    limit = limit || 2;
    const cells = grid.slice();
    const masks = buildMasks(cells);
    if (!masks) return { count: 0, solution: null };

    let count = 0;
    let first = null;

    (function recurse() {
      const pick = pickCell(cells, masks);
      if (pick.index === -1) {
        count++;
        if (!first) first = cells.slice();
        return;
      }
      if (pick.index === -2) return;

      const row = (pick.index / 9) | 0;
      const col = pick.index % 9;
      const box = boxIndexOf(row, col);

      let m = pick.mask;
      while (m) {
        const bit = m & -m;
        m ^= bit;
        const digit = BIT_TO_DIGIT[bit];

        cells[pick.index] = digit;
        masks.rows[row] |= bit;
        masks.cols[col] |= bit;
        masks.boxes[box] |= bit;

        recurse();

        masks.rows[row] &= ~bit;
        masks.cols[col] &= ~bit;
        masks.boxes[box] &= ~bit;
        cells[pick.index] = 0;

        if (count >= limit) return;
      }
    }());

    return { count: count, solution: first };
  }

  /** Solve a puzzle; returns the solution array or null when unsolvable. */
  function solve(grid) {
    const res = countSolutions(grid, 1);
    return res.count === 1 ? res.solution : null;
  }

  /**
   * Blank cells of `solution` in random order, keeping a removal only while the
   * puzzle stays uniquely solvable. Stops early at `targetClues`.
   * @returns {{ puzzle: number[], clues: number }}
   */
  function greedyCarve(solution, targetClues, rand) {
    const puzzle = solution.slice();
    const order = shuffle(
      Array.from({ length: 81 }, function (_, i) { return i; }),
      rand
    );

    let clues = 81;
    for (let k = 0; k < order.length; k++) {
      if (clues <= targetClues) break;
      const index = order[k];
      const backup = puzzle[index];

      puzzle[index] = 0;
      if (countSolutions(puzzle, 2).count !== 1) {
        puzzle[index] = backup; // removal broke uniqueness -> restore
      } else {
        clues--;
      }
    }

    return { puzzle: puzzle, clues: clues };
  }

  /**
   * One carve run: build a random solution, then greedily blank cells.
   */
  function carve(difficulty, config, rand) {
    const solution = fillRandom(rand);
    if (!solution) throw new Error('Failed to generate a complete grid');

    const carved = greedyCarve(solution, config.clues, rand);

    return {
      puzzle: carved.puzzle,
      solution: solution,
      difficulty: DIFFICULTIES[difficulty] ? difficulty : 'easy',
      clues: carved.clues
    };
  }

  /* --------------------------- difficulty grading ---------------------------
   * A human-style solver that only uses logic techniques, never guessing.
   * The hardest technique it is forced to use defines the puzzle's grade:
   *   1 naked single    2 hidden single   3 naked/hidden pairs & triples
   *   4 pointing / claiming (box-line interaction)
   *   5 X-Wing          6 XY-Wing
   * Grading lets us ship "hard" levels that are genuinely harder to reason
   * about, instead of just deleting more digits.
   * --------------------------------------------------------------------- */

  /** PEER_OF[a * 81 + b] === 1 when cells a and b share a unit. */
  const PEER_OF = (function () {
    const m = new Uint8Array(81 * 81);
    for (let i = 0; i < 81; i++) {
      const peers = PEERS[i];
      for (let k = 0; k < peers.length; k++) m[i * 81 + peers[k]] = 1;
    }
    return m;
  }());

  function bitsOf(mask) {
    const out = [];
    let m = mask;
    while (m) {
      const bit = m & -m;
      out.push(BIT_TO_DIGIT[bit]);
      m ^= bit;
    }
    return out;
  }

  /**
   * @param {number[]} puzzle
   * @returns {{ solved: boolean, level: number, advanced: number }}
   *          solved   - cracked without guessing
   *          level    - hardest technique required (0 when it could not finish)
   *          advanced - how often a level-5+ technique was used
   */
  function grade(puzzle) {
    const grid = puzzle.slice();
    const masks = buildMasks(grid);
    if (!masks) return { solved: false, level: 0, advanced: 0 };

    const cand = new Array(81).fill(0);
    let placed = 0;
    let level = 0;
    let advanced = 0;

    for (let i = 0; i < 81; i++) {
      if (grid[i]) { placed++; continue; }
      const row = (i / 9) | 0;
      const col = i % 9;
      const box = boxIndexOf(row, col);
      cand[i] = ~(masks.rows[row] | masks.cols[col] | masks.boxes[box]) & ALL_DIGITS;
    }

    function note(l) {
      if (l > level) level = l;
      if (l >= 5) advanced++;
    }

    function place(index, digit) {
      const bit = 1 << digit;
      const row = (index / 9) | 0;
      const col = index % 9;
      const box = boxIndexOf(row, col);
      grid[index] = digit;
      masks.rows[row] |= bit;
      masks.cols[col] |= bit;
      masks.boxes[box] |= bit;
      cand[index] = 0;
      const peers = PEERS[index];
      for (let k = 0; k < peers.length; k++) cand[peers[k]] &= ~bit;
      placed++;
    }

    // --- level 1: a cell with a single candidate
    function nakedSingle() {
      for (let i = 0; i < 81; i++) {
        if (grid[i] || cand[i] === 0) continue;
        if (popcount(cand[i]) === 1) {
          place(i, BIT_TO_DIGIT[cand[i]]);
          note(1);
          return true;
        }
      }
      return false;
    }

    // --- level 2: a digit that fits in only one cell of a unit
    function hiddenSingle() {
      for (let u = 0; u < UNITS.length; u++) {
        const unit = UNITS[u];
        for (let d = 1; d <= 9; d++) {
          const bit = 1 << d;
          let spot = -1;
          let count = 0;
          let taken = false;
          for (let k = 0; k < 9; k++) {
            const i = unit[k];
            if (grid[i] === d) { taken = true; break; }
            if (!grid[i] && (cand[i] & bit)) { count++; spot = i; }
          }
          if (taken || count !== 1) continue;
          place(spot, d);
          note(2);
          return true;
        }
      }
      return false;
    }

    // --- level 3: naked pairs / triples inside a unit
    function nakedSubset() {
      for (let u = 0; u < UNITS.length; u++) {
        const empties = [];
        for (let k = 0; k < 9; k++) {
          const i = UNITS[u][k];
          if (!grid[i]) empties.push(i);
        }

        for (let a = 0; a < empties.length; a++) {
          for (let b = a + 1; b < empties.length; b++) {
            const ia = empties[a];
            const ib = empties[b];
            if (popcount(cand[ia]) !== 2 || cand[ia] !== cand[ib]) continue;
            const mask = cand[ia];
            let changed = false;
            for (let k = 0; k < empties.length; k++) {
              const i = empties[k];
              if (i === ia || i === ib) continue;
              if (cand[i] & mask) { cand[i] &= ~mask; changed = true; }
            }
            if (changed) { note(3); return true; }
          }
        }

        for (let a = 0; a < empties.length; a++) {
          for (let b = a + 1; b < empties.length; b++) {
            for (let c = b + 1; c < empties.length; c++) {
              const ia = empties[a];
              const ib = empties[b];
              const ic = empties[c];
              if (popcount(cand[ia]) < 2 || popcount(cand[ib]) < 2 || popcount(cand[ic]) < 2) continue;
              const union = cand[ia] | cand[ib] | cand[ic];
              if (popcount(union) !== 3) continue;
              let changed = false;
              for (let k = 0; k < empties.length; k++) {
                const i = empties[k];
                if (i === ia || i === ib || i === ic) continue;
                if (cand[i] & union) { cand[i] &= ~union; changed = true; }
              }
              if (changed) { note(3); return true; }
            }
          }
        }
      }
      return false;
    }

    // --- level 3: two digits that can only live in the same two cells
    function hiddenSubset() {
      for (let u = 0; u < UNITS.length; u++) {
        const unit = UNITS[u];
        for (let d1 = 1; d1 <= 9; d1++) {
          for (let d2 = d1 + 1; d2 <= 9; d2++) {
            const b1 = 1 << d1;
            const b2 = 1 << d2;
            const spots1 = [];
            const spots2 = [];
            let taken = false;

            for (let k = 0; k < 9; k++) {
              const i = unit[k];
              if (grid[i] === d1 || grid[i] === d2) { taken = true; break; }
              if (grid[i]) continue;
              if (cand[i] & b1) spots1.push(i);
              if (cand[i] & b2) spots2.push(i);
            }
            if (taken) continue;
            if (spots1.length !== 2 || spots2.length !== 2) continue;
            if (spots1[0] !== spots2[0] || spots1[1] !== spots2[1]) continue;

            const keep = b1 | b2;
            let changed = false;
            for (let k = 0; k < 2; k++) {
              const i = spots1[k];
              if (cand[i] & ~keep) { cand[i] &= keep; changed = true; }
            }
            if (changed) { note(3); return true; }
          }
        }
      }
      return false;
    }

    // --- level 4: box -> line (pointing)
    function pointing() {
      for (let b = 0; b < 9; b++) {
        const unit = UNITS[18 + b];
        for (let d = 1; d <= 9; d++) {
          const bit = 1 << d;
          const spots = [];
          let taken = false;
          for (let k = 0; k < 9; k++) {
            const i = unit[k];
            if (grid[i] === d) { taken = true; break; }
            if (!grid[i] && (cand[i] & bit)) spots.push(i);
          }
          if (taken || spots.length < 2) continue;

          let sameRow = true;
          let sameCol = true;
          for (let k = 1; k < spots.length; k++) {
            if (((spots[k] / 9) | 0) !== ((spots[0] / 9) | 0)) sameRow = false;
            if (spots[k] % 9 !== spots[0] % 9) sameCol = false;
          }

          if (sameRow) {
            const row = (spots[0] / 9) | 0;
            let changed = false;
            for (let c = 0; c < 9; c++) {
              const i = row * 9 + c;
              if (grid[i] || spots.indexOf(i) !== -1) continue;
              if (cand[i] & bit) { cand[i] &= ~bit; changed = true; }
            }
            if (changed) { note(4); return true; }
          }
          if (sameCol) {
            const col = spots[0] % 9;
            let changed = false;
            for (let r = 0; r < 9; r++) {
              const i = r * 9 + col;
              if (grid[i] || spots.indexOf(i) !== -1) continue;
              if (cand[i] & bit) { cand[i] &= ~bit; changed = true; }
            }
            if (changed) { note(4); return true; }
          }
        }
      }
      return false;
    }

    // --- level 4: line -> box (claiming)
    function claiming() {
      for (let u = 0; u < 18; u++) {
        const unit = UNITS[u];
        for (let d = 1; d <= 9; d++) {
          const bit = 1 << d;
          const spots = [];
          let taken = false;
          for (let k = 0; k < 9; k++) {
            const i = unit[k];
            if (grid[i] === d) { taken = true; break; }
            if (!grid[i] && (cand[i] & bit)) spots.push(i);
          }
          if (taken || spots.length < 2) continue;

          const first = boxIndexOf((spots[0] / 9) | 0, spots[0] % 9);
          let sameBox = true;
          for (let k = 1; k < spots.length; k++) {
            if (boxIndexOf((spots[k] / 9) | 0, spots[k] % 9) !== first) { sameBox = false; break; }
          }
          if (!sameBox) continue;

          const target = UNITS[18 + first];
          let changed = false;
          for (let k = 0; k < 9; k++) {
            const i = target[k];
            if (grid[i] || unit.indexOf(i) !== -1) continue;
            if (cand[i] & bit) { cand[i] &= ~bit; changed = true; }
          }
          if (changed) { note(4); return true; }
        }
      }
      return false;
    }

    // --- level 5: X-Wing
    function xWing() {
      for (let d = 1; d <= 9; d++) {
        const bit = 1 << d;

        for (let r1 = 0; r1 < 9; r1++) {
          for (let r2 = r1 + 1; r2 < 9; r2++) {
            const c1 = [];
            const c2 = [];
            let taken = false;
            for (let c = 0; c < 9; c++) {
              const i1 = r1 * 9 + c;
              const i2 = r2 * 9 + c;
              if (grid[i1] === d || grid[i2] === d) { taken = true; break; }
              if (!grid[i1] && (cand[i1] & bit)) c1.push(c);
              if (!grid[i2] && (cand[i2] & bit)) c2.push(c);
            }
            if (taken || c1.length !== 2 || c2.length !== 2) continue;
            if (c1[0] !== c2[0] || c1[1] !== c2[1]) continue;

            let changed = false;
            for (let r = 0; r < 9; r++) {
              if (r === r1 || r === r2) continue;
              for (let k = 0; k < 2; k++) {
                const i = r * 9 + c1[k];
                if (!grid[i] && (cand[i] & bit)) { cand[i] &= ~bit; changed = true; }
              }
            }
            if (changed) { note(5); return true; }
          }
        }

        for (let colA = 0; colA < 9; colA++) {
          for (let colB = colA + 1; colB < 9; colB++) {
            const r1 = [];
            const r2 = [];
            let taken = false;
            for (let r = 0; r < 9; r++) {
              const i1 = r * 9 + colA;
              const i2 = r * 9 + colB;
              if (grid[i1] === d || grid[i2] === d) { taken = true; break; }
              if (!grid[i1] && (cand[i1] & bit)) r1.push(r);
              if (!grid[i2] && (cand[i2] & bit)) r2.push(r);
            }
            if (taken || r1.length !== 2 || r2.length !== 2) continue;
            if (r1[0] !== r2[0] || r1[1] !== r2[1]) continue;

            let changed = false;
            for (let k = 0; k < 2; k++) {
              for (let c = 0; c < 9; c++) {
                if (c === colA || c === colB) continue;
                const i = r1[k] * 9 + c;
                if (!grid[i] && (cand[i] & bit)) { cand[i] &= ~bit; changed = true; }
              }
            }
            if (changed) { note(5); return true; }
          }
        }
      }
      return false;
    }

    // --- level 6: XY-Wing (pivot {X,Y} + two pincers {X,Z} / {Y,Z})
    function xyWing() {
      for (let pivot = 0; pivot < 81; pivot++) {
        if (grid[pivot] || popcount(cand[pivot]) !== 2) continue;
        const pivotMask = cand[pivot];

        const pp = PEERS[pivot];
        for (let a = 0; a < pp.length; a++) {
          const q = pp[a];
          if (grid[q] || popcount(cand[q]) !== 2) continue;
          const shared = pivotMask & cand[q];
          if (popcount(shared) !== 1) continue;
          const zBit = cand[q] ^ shared;
          if (popcount(zBit) !== 1) continue;

          const otherPivotBit = pivotMask ^ shared;
          for (let b = 0; b < pp.length; b++) {
            const r = pp[b];
            if (r === q || grid[r]) continue;
            if (cand[r] !== (otherPivotBit | zBit)) continue;

            let changed = false;
            const pq = PEERS[q];
            for (let k = 0; k < pq.length; k++) {
              const i = pq[k];
              if (i === r || grid[i]) continue;
              if (PEER_OF[r * 81 + i] && (cand[i] & zBit)) { cand[i] &= ~zBit; changed = true; }
            }
            if (changed) { note(6); return true; }
          }
        }
      }
      return false;
    }

    // --- level 7: XYZ-Wing (pivot {X,Y,Z} + pincers {X,Y} / {X,Z})
    function xyzWing() {
      for (let pivot = 0; pivot < 81; pivot++) {
        if (grid[pivot] || popcount(cand[pivot]) !== 3) continue;
        const pivotMask = cand[pivot];

        const pp = PEERS[pivot];
        for (let a = 0; a < pp.length; a++) {
          const q = pp[a];
          if (grid[q] || popcount(cand[q]) !== 2) continue;
          if ((cand[q] & ~pivotMask) !== 0) continue; // must be a subset of the pivot

          for (let b = 0; b < pp.length; b++) {
            const r = pp[b];
            if (r === q || grid[r] || popcount(cand[r]) !== 2) continue;
            if ((cand[r] & ~pivotMask) !== 0) continue;

            const xBit = cand[q] & cand[r];
            if (popcount(xBit) !== 1) continue;

            let changed = false;
            const pq = PEERS[q];
            for (let k = 0; k < pq.length; k++) {
              const i = pq[k];
              if (i === pivot || i === r || grid[i]) continue;
              if (PEER_OF[pivot * 81 + i] && PEER_OF[r * 81 + i] && (cand[i] & xBit)) {
                cand[i] &= ~xBit;
                changed = true;
              }
            }
            if (changed) { note(7); return true; }
          }
        }
      }
      return false;
    }

    for (let guard = 0; guard < 600; guard++) {
      if (placed >= 81) break;
      if (nakedSingle()) continue;
      if (hiddenSingle()) continue;
      if (nakedSubset()) continue;
      if (hiddenSubset()) continue;
      if (pointing()) continue;
      if (claiming()) continue;
      if (xWing()) continue;
      if (xyWing()) continue;
      if (xyzWing()) continue;
      break; // stuck: would need guessing, so grade it as unsolved
    }

    return { solved: placed === 81, level: level, advanced: advanced, grid: grid };
  }

  /**
   * @param {string} difficulty easy | medium | hard | expert | master | extreme
   * @param {function} [rand] optional custom random source
   * @returns {{ puzzle: number[], solution: number[], difficulty: string, clues: number }}
   */
  /**
   * Carve candidates until one needs a technique at least as advanced as
   * `config.level`, rejecting anything that cannot be cracked by logic alone.
   */
  function generateGraded(difficulty, config, rand) {
    const started = Date.now();
    let best = null;
    let bestScore = -1;
    let fallback = null;

    for (let attempt = 0; attempt < config.attempts; attempt++) {
      const candidate = carve(difficulty, config, rand);
      const result = grade(candidate.puzzle);

      if (!result.solved) continue; // would need guessing -> not a fair puzzle
      if (!fallback) fallback = candidate;

      // keep the hardest candidate seen so far (level first, then usage count)
      const score = result.level * 100 + Math.min(result.advanced, 50);
      if (score > bestScore) {
        bestScore = score;
        best = candidate;
      }

      if (result.level >= config.level) break;
      if (Date.now() - started > config.budgetMs) break;
    }

    // fall back to any logic-solvable puzzle, then to any valid puzzle at all
    return best || fallback || carve(difficulty, config, rand);
  }

  function generate(difficulty, rand) {
    rand = rand || Math.random;
    const config = DIFFICULTIES[difficulty] || DIFFICULTIES.easy;

    // the two hardest levels are picked by the hardest technique they require
    if (config.level) return generateGraded(difficulty, config, rand);

    return carve(difficulty, config, rand);
  }

  const api = {
    generate: generate,
    solve: solve,
    countSolutions: countSolutions,
    grade: grade,
    difficulties: DIFFICULTIES,
    peersOf: function (index) {
      const row = (index / 9) | 0;
      const col = index % 9;
      const peers = [];
      for (let i = 0; i < 81; i++) {
        if (i === index) continue;
        const r = (i / 9) | 0;
        const c = i % 9;
        const sameBox = ((r / 3) | 0) === ((row / 3) | 0) && ((c / 3) | 0) === ((col / 3) | 0);
        if (r === row || c === col || sameBox) peers.push(i);
      }
      return peers;
    }
  };

  global.SudokuEngine = api;
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
}(typeof window !== 'undefined' ? window : globalThis));
