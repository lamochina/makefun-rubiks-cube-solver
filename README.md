# Rubik's Cube Solver

A self-contained Rubik's Cube solver in a single dependency-free TypeScript
file (`main.ts`, plain JavaScript syntax). It reads the ten scrambled cubes
from `/input/<id>/cube.txt` (54-letter facelet strings, Kociemba order
U R F D L B) and writes one solution per cube to
`/output/<id>/solution.txt` in half-turn metric.

## Method

Kociemba's two-phase algorithm, implemented from scratch:

- **Phase 1** brings the cube into the subgroup G1 = ⟨U, D, R2, F2, L2, B2⟩,
  where all corner twists and edge flips are zero and the four slice edges sit
  in the slice. IDA* over the twist (3⁷), flip (2¹¹) and FR-to-BR (11880)
  coordinates, pruned by two tables indexed by (slice position × twist) and
  (slice position × flip).
- **Phase 2** solves inside G1 over the corner permutation (8!), the U/D edge
  permutation (8!) and the slice-edge permutation (4!), pruned by two tables
  indexed by (slice permutation × permutation) with a parity bit, which keeps
  the bounds exact for the reachable half of each table.
- A single traversal enumerates phase-1 prefixes by increasing depth and
  completes each G1 leaf in phase 2 only while it can beat the incumbent, so
  the pass keeps improving one solution instead of restarting per length.
  The cube's inverse is searched as a second viewpoint and the better of the
  two solutions wins.

All move and pruning tables (≈7.9 M entries) are generated in memory at
startup in about 2 s; nothing is read from disk. Search effort is budgeted in
**node counts** (12 M nodes per viewpoint), never in wall-clock time, so the
output is byte-for-byte deterministic across runs and machines.

## Measured results

Local verification with the competition kit (`grade-local`, process driver):

- Practice set: **score 698,131** — all 10 cubes solved, solutions of
  16–21 moves against pars of 14–16. The house baseline (two-phase 1.0.0)
  scores 585,405 on the same set, so the entry clears the reward bar by
  ~113 k points.
- Slowest of the two grading executions: 13.9 s of the 60 s wall budget
  (the kit asks to stay near a third of it), regrade reproduced byte for byte.
- On 100 self-generated scrambles of the same shape (16–18 moves): average
  solution length 19.2 moves, average score ≈ 688 k, worst single-cube
  solve ≈ 2.1 s.

## Layout

- `main.ts` — the whole solver and the entry point.
- `LICENSE` — MIT.
- `.makefun/owner.json` — entrant wallet for make.fun.
