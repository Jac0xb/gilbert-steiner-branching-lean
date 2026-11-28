module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finsupp.Basic

/-!
# Shared Definitions for `GilbertSteiner`

Verbatim mirror of `Challenge.lean` definitions (identical imports, types, and `letI` instances)
for `comparator` compatibility.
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

end GilbertSteiner
