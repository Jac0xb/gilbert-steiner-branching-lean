# Maximal Branching Degree in High-Dimensional Gilbert–Steiner Networks (Cherkashin's Question 1.2)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving sharp upper and lower bounds on the maximal branching degree $D(d, p)$ and equal-mass branching degree $D_{\mathrm{eq}}(d, p)$ in Euclidean Gilbert–Steiner ramified transportation networks ($p \in (1/2, 1)$), resolving Cherkashin's Question 1.2 in [arXiv:2611.03403](https://arxiv.org/abs/2611.03403): proves the exact asymptotic growth exponent $\lim_{d \to \infty} \log D(d, p) / \log d = \lim_{d \to \infty} \log D_{\mathrm{eq}}(d, p) / \log d = \frac{1}{2(1-p)}$ and constructs an explicit cross-polytope star of branching degree $2d - 1 > d + 1$ as a unique global minimizer.

## Exported Theorems (`Challenge.lean`)

- `GilbertSteiner.calibration_degree_three_star`
- `GilbertSteiner.theorem1_bounded_ratio_outDeg_bound`
- `GilbertSteiner.theorem1_single_source_equal_mass_deg_bound`
- `GilbertSteiner.theorem1_general_deg_bound`
- `GilbertSteiner.theorem2_global_lower_bound`
- `GilbertSteiner.corollary3_exact_growth_exponent`
- `GilbertSteiner.proposition4_cross_polytope_star`
- `GilbertSteiner.proposition4_thresholds`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Build:** `lake build` succeeds cleanly (3,231 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) (`lean4lean` / `con-leche` / `con-ron`: `54,729 / 54,732` declarations).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- D. Cherkashin, *Question 1.2* / Gilbert–Steiner branching networks, [arXiv:2611.03403](https://arxiv.org/abs/2611.03403) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
