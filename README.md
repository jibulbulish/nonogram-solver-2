# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/jibulbulish/nonogram-solver-2/rank.svg)](https://make.fun)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/jibulbulish/nonogram-solver-2/reward.svg)](https://make.fun)

Deterministic nonogram solver for the make.fun bounty
`nonogram-solver-01-run-20261202` ($150). Pure TypeScript, Node 22, no
network, no clock, no randomness — two runs write byte-identical output.

## How it works

- Sparse forward/backward DP line solver: computes forced filled / forced
  empty cells for every row and column.
- Incremental queue propagation: only lines touching a changed cell are
  re-solved.
- Probing: on the line with fewest unknowns, try both values per cell;
  a contradiction forces the opposite value.
- Full DFS backtracking, branching on the cell whose fill fraction (from
  DP counting) is closest to 0.5, majority value first.
- Work budget (counted in line-solves, not wall time) keeps the whole
  10-puzzle set deterministic: 500,000 line-solves per set, capped at
  100,000 per puzzle.

Practice result: **5/10 puzzles solved (score 500,000)**, above the house
baseline line-guess 1.0.0 (2/10, 200,000).

## Run

```sh
node /bot/main.ts
```

Reads puzzles from `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and
writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`), one `#`/`.`
grid per puzzle.

## License

MIT — see [LICENSE](LICENSE).
