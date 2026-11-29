// Fast exact drop-in for makefun-diff 1.0.0.
//
// Same output as makefun-diff 1.0.0 on every input (same common-prefix /
// common-suffix trim, same Myers greedy search with the deletion-wins-ties
// tie-break, no edge-diagonal pruning, same patch format), but without the
// reference implementation's per-step linked-list path objects.
//
// Speed ideas:
//  1. Lines are interned to integer ids once per case (Map<string, number>),
//     so every line comparison in the search is an int comparison.
//  2. Myers' V is kept in typed arrays. For each d we store one row
//     V_d[k] = furthest old-lines-consumed x on diagonal k after the snake,
//     in a per-d typed array (Uint16 when the old text has < 65535 lines --
//     the generator caps it at 40,000 -- else Int32; the sentinel value
//     marks a diagonal no path reached). No object is allocated per
//     diagonal or per step.
//  3. The edit script is recovered by walking the stored V rows backwards,
//     re-applying the forward tie-break at every step, so the recovered
//     script is exactly the forward search's first path to both ends.
//  4. Patch rendering reuses the reference's hunk logic, inlined per line.
//
// Per-case state (the Map, the id arrays, the V rows) is created fresh
// inside run(); nothing is cached from one case to the next.

const KEEP = 0;
const DEL = 1;
const INS = 2;
const CONTEXT = 3;

/** Split `text` into lines (after every '\n'; a trailing line without '\n'
 *  is a line; the empty text has none) and intern each line to an id. */
function tokenize(text, map, lines, ids) {
  const len = text.length;
  let start = 0;
  while (start < len) {
    const idx = text.indexOf('\n', start);
    let line;
    if (idx === -1) {
      line = text.slice(start);
      start = len;
    } else {
      line = text.slice(start, idx + 1);
      start = idx + 1;
    }
    lines.push(line);
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
    }
    ids.push(id);
  }
}

/**
 * The edit-script runs [{kind, count}] of the middle slices a[0..n), b[0..m)
 * under makefun-diff's Myers search. Returns runs in forward order.
 */
function myersRuns(a, b, n, m) {
  if (n === 0) return m === 0 ? [] : [[INS, m]];
  if (m === 0) return [[DEL, n]];

  const Row = n > 65534 ? Int32Array : Uint16Array;
  const NONE = n > 65534 ? -1 : 65535;
  const trace = [];

  // d = 0: the opening snake.
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  const row0 = new Row(1);
  row0[0] = x;
  trace.push(row0);

  let D = 0;
  if (x !== n || y !== m) {
    let found = false;
    for (let d = 1; d <= n + m; d++) {
      const row = new Row(2 * d + 1);
      trace.push(row);
      const prev = trace[d - 1];
      for (let k = -d; k <= d; k += 2) {
        const idx = k + d;
        let xDel = -1;
        let xIns = -1;
        let canDel = false;
        let canIns = false;
        if (k > -d) {
          const v = prev[k + d - 2];
          if (v !== NONE && v < n) {
            canDel = true;
            xDel = v + 1;
          }
        }
        if (k < d) {
          const v = prev[k + d];
          if (v !== NONE) {
            // Predecessor on diagonal k+1 has consumed v-(k+1) new lines;
            // an insertion is possible only while that is < m.
            if (v - (k + 1) < m) {
              canIns = true;
              xIns = v;
            }
          }
        }
        if (!canDel && !canIns) {
          row[idx] = NONE;
          continue;
        }
        // Furthest into the old text wins; a tie goes to the deletion.
        let xx = canDel && (!canIns || xDel >= xIns) ? xDel : xIns;
        let yy = xx - k;
        while (xx < n && yy < m && a[xx] === b[yy]) {
          xx++;
          yy++;
        }
        row[idx] = xx;
        if (xx === n && yy === m) {
          D = d;
          found = true;
          break;
        }
      }
      if (found) break;
    }
    if (!found) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Backtrack: re-apply the forward tie-break at each d.
  const rev = [];
  let xx = n;
  let yy = m;
  for (let d = D; d > 0; d--) {
    const k = xx - yy;
    const prev = trace[d - 1];
    let canDel = false;
    let canIns = false;
    let vDel = 0;
    let vIns = 0;
    if (k > -d) {
      const v = prev[k + d - 2];
      if (v !== NONE && v < n) {
        canDel = true;
        vDel = v;
      }
    }
    if (k < d) {
      const v = prev[k + d];
      if (v !== NONE && v - (k + 1) < m) {
        canIns = true;
        vIns = v;
      }
    }
    const xDel = canDel ? vDel + 1 : -1;
    const xIns = canIns ? vIns : -1;
    let isDel;
    if (canDel && (!canIns || xDel >= xIns)) isDel = true;
    else if (canIns) isDel = false;
    else throw new Error('makefun-diff: backtrack found no predecessor');
    const xPre = isDel ? xDel : xIns;
    const snake = xx - xPre;
    if (snake > 0) rev.push([KEEP, snake]);
    rev.push([isDel ? DEL : INS, 1]);
    if (isDel) {
      xx = vDel;
      yy = xx - (k - 1);
    } else {
      xx = vIns;
      yy = xx - (k + 1);
    }
  }
  if (xx > 0) rev.push([KEEP, xx]);

  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const seg = rev[i];
    const last = runs.length ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last[0] === seg[0]) last[1] += seg[1];
    else runs.push([seg[0], seg[1]]);
  }
  return runs;
}

/** A line as the patch writes it: op + line, plus a '%' line when the line
 *  had no trailing newline. */
function written(out, op, line) {
  if (line.charCodeAt(line.length - 1) === 10) out.push(op + line);
  else out.push(op + line + '\n%\n');
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }

  const map = new Map();
  const oldLines = [];
  const newLines = [];
  const oldIds = [];
  const newIds = [];
  tokenize(input.old, map, oldLines, oldIds);
  tokenize(input.new, map, newLines, newIds);
  const N = oldLines.length;
  const M = newLines.length;
  const a = Int32Array.from(oldIds);
  const b = Int32Array.from(newIds);

  let prefix = 0;
  while (prefix < N && prefix < M && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < N - prefix && suffix < M - prefix && a[N - 1 - suffix] === b[M - 1 - suffix]) suffix++;

  const mid = myersRuns(
    a.subarray(prefix, N - suffix),
    b.subarray(prefix, M - suffix),
    N - prefix - suffix,
    M - prefix - suffix,
  );

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs.length ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (const r of mid) pushRun(r[0], r[1]);
  pushRun(KEEP, suffix);

  // Change runs, then hunks (runs at most 2*CONTEXT kept lines apart share).
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    const kind = r[0];
    const count = r[1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes.length ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DEL) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  const hunks = [];
  for (const c of changes) {
    const h = hunks.length ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, N - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) written(out, '=', oldLines[at]);
      for (let i = 0; i < c.dels; i++) written(out, '-', oldLines[c.o + i]);
      for (let i = 0; i < c.ins; i++) written(out, '+', newLines[c.p + i]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) written(out, '=', oldLines[at]);
  }
  return out.join('');
}
