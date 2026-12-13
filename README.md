# Exact quantization to a rational step

Status: in progress

## Question

Given a positive rational step `h` and a rounding mode `m`, quantize a rational `x` to the grid `hℤ`:

```
quantize h m x = h * round m (x / h)
```

Which properties hold exactly, in rational arithmetic, for every positive rational step (not only powers of
ten or two)? Typical uses: currency amounts with a minimum unit (`h = 1/100`, `h = 1/20`, `h = 1`),
fixed-point formats, and quantization of images and signals.

The study is written in Lean 4 using only Lean core (`Rat` from `Init/Data/Rat`; no Mathlib, no Batteries).

## Definitions

In [`ExactQuantization/Basic.lean`](ExactQuantization/Basic.lean):

| mode | `round m t` |
|---|---|
| `floor` | `⌊t⌋` (`Rat.floor`) |
| `ceil` | `⌈t⌉` (`Rat.ceil`) |
| `towardZero` | `⌊t⌋` if `0 ≤ t`, else `⌈t⌉` |
| `awayFromZero` | `⌈t⌉` if `0 ≤ t`, else `⌊t⌋` |
| `nearestTiesUp` | `⌊t + 1/2⌋` (`roundHalfUp`) |
| `nearestTiesDown` | `⌈t - 1/2⌉` (`roundHalfDown`) |
| `nearestTiesAway` | `roundHalfUp t` if `0 ≤ t`, else `roundHalfDown t` |
| `nearestTiesEven` | `roundHalfUp t` if it equals `roundHalfDown t` (no tie); otherwise the even one of the two |

`Mode.neg` maps `floor ↔ ceil`, `nearestTiesUp ↔ nearestTiesDown`, and every other mode to itself.

## Claims

Theorems are in [`ExactQuantization/Theorems.lean`](ExactQuantization/Theorems.lean); all assume `0 < h`
except (a). "Proof written" means a complete Lean proof without `sorry` is in the repository; it counts as
proved only after CI (`lake build` and the axiom check) passes on the commit. No Lean run has been made yet.

| | claim | Lean name | status |
|---|---|---|---|
| (a) | `∃ k : Int, quantize h m x = h * k` (any `h`) | `quantize_mem_grid` | proof written, not yet checked |
| (b) | `quantize h m (quantize h m x) = quantize h m x` | `quantize_idem` | proof written, not yet checked |
| (c) | floor: `q ≤ x ∧ x - q < h` | `quantize_floor_error` | proof written, not yet checked |
| (c) | ceil: `x ≤ q ∧ q - x < h` | `quantize_ceil_error` | proof written, not yet checked |
| (c) | toward zero: for `0 ≤ x` as floor, for `x < 0` as ceil | `quantize_towardZero_error` | proof written, not yet checked |
| (c) | away from zero: for `0 ≤ x` as ceil, for `x < 0` as floor | `quantize_awayFromZero_error` | proof written, not yet checked |
| (c) | nearest modes: `Rat.abs (q - x) ≤ h / 2` | `quantize_nearestTies{Even,Away,Up,Down}_error` | proof written, not yet checked |
| (d) | `x ≤ y → quantize h m x ≤ quantize h m y`, every mode | `quantize_mono` | proof written, not yet checked |
| (e) | `quantize h m (-x) = -quantize h m.neg x`, every mode | `quantize_neg` | proof written, not yet checked |
| (f) | rounding to `1/100` then `1/10` (ties away) can differ from rounding directly to `1/10`: `x = 45/1000` gives `1/10` vs `0` | `example`s in `Examples.lean` | checked by `decide +kernel` when built |
| (g) | rounding to `1/100` then `1/20` (nearest modes) equals rounding directly to `1/20` | — | not proved; no counterexample found by a search outside Lean (all multiples of `1/100000` in `[-2, 2]`, ties-away and ties-even) |

Here `q = quantize h m x`. Worked values for `h = 1/100`, `1/20`, `1` are `example`s in
[`ExactQuantization/Examples.lean`](ExactQuantization/Examples.lean) (checked by kernel evaluation, no
`native_decide`). An example checks one input; it does not prove a claim.

About (g): midpoints of the `1/20` grid are odd multiples of `1/40`, which are not multiples of `1/100`, so
the first rounding cannot land on a tie of the second. This is an informal argument, not a proof here.

## Not covered

- Representability: results are exact rationals. Whether `q` fits a fixed width (an integer type, a decimal
  or binary floating-point format) is not studied.
- Other rounding systems: stochastic rounding, rounding to odd, ties to a fixed digit, rounding of
  floating-point operations, and rounding to non-uniform grids.
- Steps `h ≤ 0`.
- Performance and implementation of rounding in programs.
- A general theorem on double rounding (when rounding to `h₁` then `h₂` equals rounding to `h₂`).

## Reproduce

```sh
lake build                    # builds the library, including the examples
lake env lean axioms.lean     # prints the axioms of every theorem
```

The toolchain is in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`).

## CI

[`.github/workflows/ci.yml`](.github/workflows/ci.yml) calls the reusable workflow
`kamiazya/shared-research-ci/.github/workflows/lean.yml`, pinned by full commit SHA. It runs `lake build`
and checks with `axioms.lean` that no theorem depends on `sorryAx` or on an axiom outside `propext`,
`Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0. See [LICENSE](LICENSE).
