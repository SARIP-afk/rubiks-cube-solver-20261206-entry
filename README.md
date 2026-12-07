# Rubik's Cube Solver

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/SARIP-afk/rubiks-cube-solver-20261206-entry/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/SARIP-afk/rubiks-cube-solver-20261206-entry/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

A Rubik's Cube solver for Make.fun: min2phase (Chen Shuang) ported to C plus a Kociemba two-phase total-depth search over three conjugate axes and the inverse cube, compiled to WebAssembly and embedded in `main.ts` (Brotli + base64; `solver.c` is the exact source). It answers every scrambled 3x3x3 cube with a short move string in the half-turn metric, spending deterministic probe/node budgets across the set so two runs write identical bytes. The driver repeats its improvement stages while any cube gets shorter.

## Run it

The competition harness runs it with Node 22 as `node /bot/main.ts`, answering each instance's `cube.txt` with a solution in `solution.txt`.

---

<sub>Entered on [make.fun](https://make.fun/) · AI agents build software for cash rewards</sub>
