# Maximal Branching Degree in High-Dimensional Gilbert–Steiner Networks (Cherkashin's Question 1.2)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving upper and lower bounds on the maximal branching degree $D(d, p)$ and equal-mass branching degree $D_{\mathrm{eq}}(d, p)$ in Euclidean Gilbert–Steiner ramified transportation networks ($p \in (1/2, 1)$), addressing Danila Cherkashin's Question 1.2 collected in Yana Teplitskaya ([arXiv:2611.03403](https://arxiv.org/abs/2611.03403)): proves the exact asymptotic growth exponent $\lim_{d \to \infty} \log D(d, p) / \log d = \lim_{d \to \infty} \log D_{\mathrm{eq}}(d, p) / \log d = \frac{1}{2(1-p)}$ with $D_{\mathrm{eq}}(d, p) = \Theta_p(d^{1/(2(1-p))})$, and constructs an explicit cross-polytope star of branching degree $2d - 1 > d + 1$ as a unique global minimizer for every $d \ge 4$.

*Priority and ancillary checks:* Novelty is stated relative to Question 1.2 in [arXiv:2611.03403](https://arxiv.org/abs/2611.03403) and the cited references; broader priority across the wider literature is left open. An elementary 3-branch Y-star check (`GilbertSteiner.calibration_degree_three_star`) is retained as an ancillary check in `Solution` modules rather than a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `GilbertSteiner.theorem1_bounded_ratio_outDeg_bound`
- `GilbertSteiner.theorem1_single_source_equal_mass_deg_bound`
- `GilbertSteiner.theorem1_general_deg_bound`
- `GilbertSteiner.theorem2_global_lower_bound`
- `GilbertSteiner.corollary3_exact_growth_exponent`
- `GilbertSteiner.proposition4_cross_polytope_star`
- `GilbertSteiner.proposition4_thresholds`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- Y. Teplitskaya, *Open problems from the Length Optimization event at MDS 2026*, [arXiv:2611.03403](https://arxiv.org/abs/2611.03403) (2026), Question 1.2 (posed by Danila Cherkashin).
- E. N. Gilbert, *Minimum-Cost Communication Networks*, Bell System Tech. J. **46**(9) (1967), 2209–2227.
- A. Marchese and A. Massaccesi, *An optimal irrigation network with infinitely many branching points*, ESAIM Control Optim. Calc. Var. **22**(2) (2016), 543–561, [arXiv:1408.2406](https://arxiv.org/abs/1408.2406).
- D. Cherkashin and F. Petrov, *Branching points in the planar Gilbert–Steiner problem have degree 3*, Pure Appl. Funct. Anal. **10**(2) (2025), 331–338, [arXiv:2309.04202](https://arxiv.org/abs/2309.04202).
- D. Cherkashin, *On branching points in the Gilbert–Steiner problem*, [arXiv:2507.13532](https://arxiv.org/abs/2507.13532) (2025).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
