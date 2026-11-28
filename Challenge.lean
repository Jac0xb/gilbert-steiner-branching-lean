module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finsupp.Basic

/-!
# MDS 2026 Problem 1 (`arXiv:2611.03403`): Exact Polynomial Growth Exponent of Maximal Branching Degrees in the Higher-Dimensional Gilbert–Steiner Problem

Literal Euclidean finite-directed-network formulation of the Gilbert–Steiner problem in
`ℝ^d = EuclideanSpace ℝ (Fin d)` with cost `∑_e ‖v - u‖ * f_e^p` (`p ∈ (1/2, 1)`), settling
Danila Cherkashin's open problem (Section 1 of `arXiv:2611.03403`):
- Exact calibration on the symmetric 3-branch Y-star (`Cost = 1 + 2^{1-p}`, unique global minimizer).
- **Theorem 1:** Matching polynomial upper bounds for equal/bounded-ratio masses (`O_p(d^{1/(2(1-p))})`)
  and arbitrary unequal-mass multi-source networks (`O_p(d^{1/(2(1-p))} (log d)^2)`).
- **Theorem 2:** Matching global single-source equal-mass lower bound `≥ c_*(p) d^{1/(2(1-p))}`
  realized by a **unique** global minimizer.
- **Corollary 3:** Exact asymptotic growth exponent `lim_{d → ∞} log D(d, p) / log d = 1 / (2(1 - p))`
  for both `D(d, p)` and `D_eq(d, p)`, and `D_eq(d, p) = Θ_p(d^{1/(2(1-p))})`.
- **Proposition 4:** Explicit deterministic cross-polytope star of degree `2d - 1 > d + 1` for
  every `d ≥ 4` (with sharp sufficient inequality and both `p → 1⁻` and `d → ∞` thresholds).
-/

@[expose] public section

namespace GilbertSteiner

/-- Standard `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A finite directed Gilbert–Steiner flow network embedded in `ℝ^d`: a finitely supported
positive flow `flow (u, v) > 0` on non-loop ordered pairs `u ≠ v` in `ℝ^d`. -/
structure GSNetwork (d : ℕ) where
  flow : (Rn d × Rn d) →₀ ℝ
  flow_pos : ∀ e ∈ flow.support, 0 < flow e
  non_loop : ∀ e ∈ flow.support, e.1 ≠ e.2

namespace GSNetwork

/-- Gilbert–Steiner `p`-cost `∑_{e ∈ E} ‖e.2 - e.1‖ * f_e^p`. -/
noncomputable def cost {d : ℕ} (G : GSNetwork d) (p : ℝ) : ℝ :=
  G.flow.sum fun e m => dist e.1 e.2 * m ^ p

/-- Net outgoing minus incoming flow at every point `v ∈ ℝ^d` (Kirchhoff divergence). -/
noncomputable def netFlow {d : ℕ} (G : GSNetwork d) : Rn d →₀ ℝ :=
  G.flow.sum fun e m => Finsupp.single e.1 m - Finsupp.single e.2 m

/-- Admissibility for a finitely supported signed boundary balance `μ = μ⁺ - μ⁻`. -/
def Admissible {d : ℕ} (G : GSNetwork d) (μ : Rn d →₀ ℝ) : Prop :=
  G.netFlow = μ

/-- Finite set of active outgoing edges `(v, w)` leaving `v`. -/
noncomputable def outEdges {d : ℕ} (G : GSNetwork d) (v : Rn d) : Finset (Rn d × Rn d) :=
  letI := Classical.decEq (Rn d)
  G.flow.support.filter fun e => e.1 = v

/-- Finite set of active incoming edges `(u, v)` entering `v`. -/
noncomputable def inEdges {d : ℕ} (G : GSNetwork d) (v : Rn d) : Finset (Rn d × Rn d) :=
  letI := Classical.decEq (Rn d)
  G.flow.support.filter fun e => e.2 = v

/-- Out-degree of vertex `v` in `G`. -/
noncomputable def outDeg {d : ℕ} (G : GSNetwork d) (v : Rn d) : ℕ :=
  (G.outEdges v).card

/-- In-degree of vertex `v` in `G`. -/
noncomputable def inDeg {d : ℕ} (G : GSNetwork d) (v : Rn d) : ℕ :=
  (G.inEdges v).card

/-- Total degree `inDeg v + outDeg v` of vertex `v` in `G`. -/
noncomputable def deg {d : ℕ} (G : GSNetwork d) (v : Rn d) : ℕ :=
  G.inDeg v + G.outDeg v

/-- Finite set of vertices incident to at least one active edge of `G`. -/
noncomputable def vertices {d : ℕ} (G : GSNetwork d) : Finset (Rn d) :=
  letI := Classical.decEq (Rn d)
  G.flow.support.image Prod.fst ∪ G.flow.support.image Prod.snd

end GSNetwork

/-- Global optimality of `G` for boundary balance `μ` and exponent `p`. -/
def IsGlobalMinimizer {d : ℕ} (G : GSNetwork d) (μ : Rn d →₀ ℝ) (p : ℝ) : Prop :=
  G.Admissible μ ∧ ∀ G' : GSNetwork d, G'.Admissible μ → G.cost p ≤ G'.cost p

/-- Local optimality of `G` for `(μ, p)` in the vertex `δ`-neighborhood topology: there exists
`δ > 0` such that `G.cost p ≤ G'.cost p` for every admissible `G'` whose vertices all lie within
distance `< δ` of `G.vertices`. -/
def IsLocallyOptimal {d : ℕ} (G : GSNetwork d) (μ : Rn d →₀ ℝ) (p : ℝ) : Prop :=
  G.Admissible μ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ G' : GSNetwork d, G'.Admissible μ →
      (∀ v ∈ G'.vertices, ∃ u ∈ G.vertices, dist v u < δ) →
      G.cost p ≤ G'.cost p

/-- `O` is a branching point of `(G, μ)` if it is internal (`μ O = 0`) with `deg O ≥ 3`. -/
def IsBranchingPoint {d : ℕ} (G : GSNetwork d) (μ : Rn d →₀ ℝ) (O : Rn d) : Prop :=
  μ O = 0 ∧ 3 ≤ G.deg O

/-- `μ` is a single-source instance: at most one point carries positive supply. -/
def IsSingleSource {d : ℕ} (μ : Rn d →₀ ℝ) : Prop :=
  ∃ s : Rn d, ∀ x : Rn d, 0 < μ x → x = s

/-- All outgoing edges of `O` carry the same mass. -/
def HasEqualOutMasses {d : ℕ} (G : GSNetwork d) (O : Rn d) : Prop :=
  ∀ e₁ ∈ G.outEdges O, ∀ e₂ ∈ G.outEdges O, G.flow e₁ = G.flow e₂

/-- All outgoing edge masses at `O` lie within ratio `α`. -/
def HasBoundedOutMassRatio {d : ℕ} (G : GSNetwork d) (O : Rn d) (α : ℝ) : Prop :=
  ∀ e₁ ∈ G.outEdges O, ∀ e₂ ∈ G.outEdges O, G.flow e₁ ≤ α * G.flow e₂

/-- Set of branching degrees achieved at branching points of globally optimal networks in `ℝ^d`. -/
def achievedBranchingDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
  {k : ℕ | ∃ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
    IsGlobalMinimizer G μ p ∧ IsBranchingPoint G μ O ∧ G.deg O = k}

/-- Set of branching degrees achieved at equal-mass branching points of globally optimal
single-source networks in `ℝ^d`. -/
def achievedEqualMassDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
  {k : ℕ | ∃ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
    IsSingleSource μ ∧ IsGlobalMinimizer G μ p ∧ IsBranchingPoint G μ O ∧
    HasEqualOutMasses G O ∧ G.deg O = k}

/-- Maximal branching degree `D(d, p)` over all globally optimal Gilbert–Steiner networks in `ℝ^d`. -/
noncomputable def maxBranchingDeg (d : ℕ) (p : ℝ) : ℕ :=
  sSup (achievedBranchingDegrees d p)

/-- Maximal single-source equal-mass branching degree `D_eq(d, p)` in `ℝ^d`. -/
noncomputable def maxEqualMassBranchingDeg (d : ℕ) (p : ℝ) : ℕ :=
  sSup (achievedEqualMassDegrees d p)

/-- Number of dyadic-shell congruence classes `L(d, p) := ⌈log₂(2pd) / (1 - p)⌉ + 1`. -/
noncomputable def dyadicClasses (d : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)) + 1

/-- **Calibration Check (Symmetric 3-Branch Y-Star):** For every `d ≥ 2` and `p ∈ (1/2, 1)`,
the symmetric 2-sink star `T*` with trunk `(-e_d, 0)` (flow `1`) and two unit leaves `(0, v₁)`,
`(0, v₂)` (flow `1/2` each) has exact cost `1 + 2^{1-p}`, branching degree `3`, and is the unique
global minimizer (up to degree-2 edge subdivisions). -/
theorem calibration_degree_three_star (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    ∃ (μ : Rn d →₀ ℝ) (Tstar : GSNetwork d),
      IsSingleSource μ ∧ IsGlobalMinimizer Tstar μ p ∧ IsBranchingPoint Tstar μ 0 ∧
      HasEqualOutMasses Tstar 0 ∧ Tstar.deg 0 = 3 ∧ Tstar.cost p = 1 + (2 : ℝ) ^ (1 - p) ∧
      (∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ Tstar.cost p →
        G.cost p = Tstar.cost p ∧ G.deg 0 = 3 ∧
        ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = Tstar)) := by
  sorry

/-- **Theorem 1a (Sharp Bounded-Ratio Out-Degree Upper Bound, Eq. (1)):** For every `d ≥ 2`,
`p ∈ (1/2, 1)`, `α ≥ 1`, and every vertex `O` of any locally optimal Gilbert–Steiner network in
`ℝ^d` whose outgoing masses have ratio `≤ α`,
`outDeg(O) ≤ ((α^p / 2^p) √(2π d))^{1/(1-p)}`. -/
theorem theorem1_bounded_ratio_outDeg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (α : ℝ) (hα : 1 ≤ α)
    (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d)
    (hG : IsLocallyOptimal G μ p) (hRatio : HasBoundedOutMassRatio G O α) :
    (G.outDeg O : ℝ) ≤
      (α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ))) ^ (1 / (1 - p)) := by
  sorry

/-- **Theorem 1b (Single-Source Equal-Mass Upper Bound, Eq. (2)):** For every `d ≥ 2`,
`p ∈ (1/2, 1)`, and every internal equal-mass vertex `O` of any globally optimal single-source
Gilbert–Steiner network in `ℝ^d`,
`deg(O) ≤ 1 + (√(2π d) / 2^p)^{1/(1-p)}`.
In particular, `achievedEqualMassDegrees d p` is bounded above and
`D_eq(d, p) ≤ 1 + (√(2π d) / 2^p)^{1/(1-p)}`. -/
theorem theorem1_single_source_equal_mass_deg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsSingleSource μ → IsGlobalMinimizer G μ p → μ O = 0 → HasEqualOutMasses G O →
      (G.deg O : ℝ) ≤
        1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p))) ∧
    BddAbove (achievedEqualMassDegrees d p) ∧
    (maxEqualMassBranchingDeg d p : ℝ) ≤
      1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) := by
  sorry

/-- **Theorem 1c (General Arbitrary-Mass Multi-Source Upper Bound, Eq. (3)):** Without any
assumption on mass ratios or number of sources, every vertex `O` of any locally optimal
Gilbert–Steiner network in `ℝ^d` (`d ≥ 2`, `p ∈ (1/2, 1)`) satisfies
`deg(O) ≤ 2 L(d, p) (24 + 4 ln d) (2π)^{(2p-1)/(2(1-p))} d^{1/(2(1-p))}`.
In particular, `achievedBranchingDegrees d p` is bounded above and `D(d, p)` satisfies the same
polynomial bound. -/
theorem theorem1_general_deg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    let B : ℝ := 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
      (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p)))
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsLocallyOptimal G μ p → (G.deg O : ℝ) ≤ B) ∧
    BddAbove (achievedBranchingDegrees d p) ∧
    (maxBranchingDeg d p : ℝ) ≤ B := by
  sorry

/-- **Theorem 2 (Matching Global Single-Source Lower Bound — Unique Global Minimizer, Eq. (4)):**
For every fixed `p ∈ (1/2, 1)`, there exist `c > 0` and `d₀ ≥ 3` such that for every `d ≥ d₀`,
there exists a single-source equal-mass Gilbert–Steiner instance in `ℝ^d` whose **unique** global
minimizer (up to degree-2 subdivisions) is a star network with branching degree
`≥ c * d^{1/(2(1-p))}` at `0`. In particular, `D(d, p) ≥ D_eq(d, p) ≥ c * d^{1/(2(1-p))}`. -/
theorem theorem2_global_lower_bound (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    ∃ (c : ℝ), 0 < c ∧ ∃ (d₀ : ℕ), 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d →
        ∃ (μ : Rn d →₀ ℝ) (Tstar : GSNetwork d),
          IsSingleSource μ ∧ IsGlobalMinimizer Tstar μ p ∧ IsBranchingPoint Tstar μ 0 ∧
          HasEqualOutMasses Tstar 0 ∧
          c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (Tstar.deg 0 : ℝ) ∧
          (∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ Tstar.cost p →
            G.cost p = Tstar.cost p ∧ G.deg 0 = Tstar.deg 0 ∧
            ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = Tstar)) ∧
          c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxEqualMassBranchingDeg d p : ℝ) ∧
          c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxBranchingDeg d p : ℝ) := by
  sorry

/-- **Corollary 3 (Exact Asymptotic Growth Exponent, Eq. (5)):** For every fixed `p ∈ (1/2, 1)`,
both `log D(d, p) / log d` and `log D_eq(d, p) / log d` converge to `1 / (2(1 - p))` as `d → ∞`,
and `D_eq(d, p) = Θ_p(d^{1/(2(1-p))})`. -/
theorem corollary3_exact_growth_exponent (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    Filter.Tendsto (fun d : ℕ => Real.log (maxBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    Filter.Tendsto (fun d : ℕ => Real.log (maxEqualMassBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    (∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxEqualMassBranchingDeg d p : ℝ) ∧
      (maxEqualMassBranchingDeg d p : ℝ) ≤ C * (d : ℝ) ^ (1 / (2 * (1 - p)))) := by
  sorry

/-- **Proposition 4a (Explicit Deterministic Cross-Polytope Star, Eq. (6)):** For every `d ≥ 4`
and `p ∈ (1/2, 1)` satisfying Eq. (6), the single-source star over the `(d-1)`-dimensional regular
cross-polytope is the unique global minimizer (up to degree-2 subdivisions), realizing exact
branching degree `2d - 1 > d + 1`. -/
theorem proposition4_cross_polytope_star (d : ℕ) (hd : 4 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hcond : ∀ s : ℕ, 2 ≤ s → s ≤ 2 * d - 3 →
      (s : ℝ) ^ 2 * ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1)) +
        (1 - ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1))) *
          (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) < (s : ℝ) ^ (2 * p)) :
    ∃ (μ : Rn d →₀ ℝ) (Tstar : GSNetwork d),
      IsSingleSource μ ∧ IsGlobalMinimizer Tstar μ p ∧ IsBranchingPoint Tstar μ 0 ∧
      HasEqualOutMasses Tstar 0 ∧ Tstar.deg 0 = 2 * d - 1 ∧
      (∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ Tstar.cost p →
        G.cost p = Tstar.cost p ∧ G.deg 0 = 2 * d - 1 ∧
        ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = Tstar)) ∧
      2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧
      2 * d - 1 ≤ maxBranchingDeg d p := by
  sorry

/-- **Proposition 4b (Thresholds for the Cross-Polytope Star):** For every fixed `d ≥ 4`,
`2d - 1 ≤ D_eq(d, p) ≤ D(d, p)` holds for all `p` sufficiently close to `1`; and for every fixed
`p ∈ (1/2, 1)`, `2d - 1 ≤ D_eq(d, p) ≤ D(d, p)` holds for all sufficiently large `d`. -/
theorem proposition4_thresholds :
    (∀ d : ℕ, 4 ≤ d → ∃ p₀ : ℝ, 1 / 2 < p₀ ∧ p₀ < 1 ∧
      ∀ p : ℝ, p₀ < p → p < 1 →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) ∧
    (∀ p : ℝ, 1 / 2 < p → p < 1 → ∃ d₁ : ℕ, 4 ≤ d₁ ∧
      ∀ d : ℕ, d₁ ≤ d →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) := by
  sorry

end GilbertSteiner
