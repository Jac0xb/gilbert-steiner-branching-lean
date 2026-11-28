module

public import GilbertSteiner.Defs
public import GilbertSteiner.UpperBound
public import GilbertSteiner.Concentration
public import GilbertSteiner.Calibration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Matching Global Lower Bound (Theorem 2) and Deterministic Cross-Polytope Star (Proposition 4)

Proves:
- **Theorem 2 (`theorem2_global_lower_bound_proof`):** For every fixed `p ∈ (1/2, 1)`, there exist
  explicit `c > 0` and `d₀ ≥ 3` such that for all `d ≥ d₀`, embedding the deterministic discrete
  Rademacher configuration (`Concentration.exists_good_unit_vectors`) into `e_d^⊥ ⊂ ℝ^d` satisfies
  Lemma 3's strict calibration condition `(S)`, yielding a single-source equal-mass instance whose
  unique global minimizer is a star with branching degree `≥ c * d^{1/(2(1-p))}`.
- **Proposition 4a (`proposition4_cross_polytope_star_proof`):** For every `d ≥ 4` and
  `p ∈ (1/2, 1)` satisfying Eq. (6), the cross-polytope star of degree `2d - 1` is the unique
  global minimizer.
- **Proposition 4b (`proposition4_thresholds_proof`):** Verifies Eq. (6) both for every fixed
  `d ≥ 4` as `p → 1⁻` and for every fixed `p ∈ (1/2, 1)` as `d → ∞`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace GilbertSteiner.LowerBound

open GilbertSteiner
open GilbertSteiner.UpperBound
open GilbertSteiner.Concentration
open GilbertSteiner.Calibration

/-! ### 1. Equator Embedding, Antipodal Cancellation, and Lifting to `maxBranchingDeg` -/

/-- Isometric embedding of `ℝ^{d - 1}` into the equator `e_d^⊥ ⊂ ℝ^d` (`d ≥ 2`). -/
noncomputable def embedEquator (d : ℕ) (_hd : 2 ≤ d) (x : Rn (d - 1)) : Rn d :=
  WithLp.toLp 2 fun a : Fin d => if h : a.1 < d - 1 then x.ofLp ⟨a.1, h⟩ else 0

private lemma embedEquator_orth (d : ℕ) (hd : 2 ≤ d) (x : Rn (d - 1)) :
    ⟪embedEquator d hd x, eLast d hd⟫_ℝ = 0 := by
  unfold embedEquator eLast basisVec
  rw [PiLp.inner_apply, Finset.sum_eq_zero]
  intro a _
  by_cases ha : a.1 < d - 1
  · have hne : a ≠ (⟨d - 1, by omega⟩ : Fin d) := fun h => by
      have := congrArg (Fin.val : Fin d → ℕ) h; dsimp at this; omega
    simp [ha, hne]
  · simp [ha]

private lemma embedEquator_norm (d : ℕ) (hd : 2 ≤ d) (x : Rn (d - 1)) :
    ‖embedEquator d hd x‖ = ‖x‖ := by
  have hsq : ‖embedEquator d hd x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ a : Fin d, ‖(embedEquator d hd x).ofLp a‖ ^ 2 =
        ∑ a : Fin d with a.1 < d - 1, ‖(embedEquator d hd x).ofLp a‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot => ?_
      have hge : ¬ a.1 < d - 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [embedEquator, hge]
    rw [hsplit]
    refine Finset.sum_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin (d - 1) → ℕ) h))
      (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
      (fun a ha => by
        have hlt : a.1 < d - 1 := (Finset.mem_filter.mp ha).2
        simp [embedEquator, hlt])
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma embedEquator_sum_smul {d m : ℕ} (hd : 2 ≤ d) (u : Fin m → Rn (d - 1))
    (J : Finset (Fin m)) (σ : Fin m → ℝ) :
    ∑ j ∈ J, σ j • embedEquator d hd (u j) = embedEquator d hd (∑ j ∈ J, σ j • u j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    ext a
    simp only [Finset.sum_empty, embedEquator, WithLp.ofLp_toLp]
    split_ifs <;> rfl
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
    ext a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embedEquator, WithLp.ofLp_toLp]
    split_ifs <;> ring

/-- **Antipodal-Pair Cancellation:** For any `A ⊆ Fin (2 * m)`, canceling all antipodal pairs
`{j, j + m} ⊆ A` leaves a signed subset `(J, σ)` (`J ⊆ Fin m`, `|σ j| = 1`) such that
`∑_{i ∈ A} uFull u i = ∑_{j ∈ J} σ j • u j`, `J.card ≤ min(A.card, 2*m - A.card, m)`, and
`A.card % 2 = J.card % 2`. -/
private lemma antipodal_cancel {d m : ℕ} (u : Fin m → Rn d) (A : Finset (Fin (2 * m))) :
    ∃ (J : Finset (Fin m)) (σ : Fin m → ℝ),
      (∀ j, |σ j| = 1) ∧
      ∑ i ∈ A, uFull u i = ∑ j ∈ J, σ j • u j ∧
      J.card ≤ A.card ∧
      J.card ≤ 2 * m - A.card ∧
      J.card ≤ m ∧
      A.card % 2 = J.card % 2 := by
  classical
  let lo : Fin m → Fin (2 * m) := fun j => ⟨j.1, by omega⟩
  let hi : Fin m → Fin (2 * m) := fun j => ⟨j.1 + m, by omega⟩
  let J : Finset (Fin m) := Finset.univ.filter fun j =>
    (lo j ∈ A ∧ hi j ∉ A) ∨ (lo j ∉ A ∧ hi j ∈ A)
  let σ : Fin m → ℝ := fun j => if lo j ∈ A then 1 else -1
  have hσ : ∀ j, |σ j| = 1 := fun j => by dsimp only [σ]; split_ifs <;> norm_num
  -- Split sums over `Fin (2 * m)` into pairs `(lo j, hi j)`
  have hsplit_sum : ∀ {M : Type} [AddCommMonoid M] (g : Fin (2 * m) → M),
      ∑ i : Fin (2 * m), g i = ∑ j : Fin m, (g (lo j) + g (hi j)) := by
    intro M _ g
    have h1 : ∑ i : Fin (2 * m), g i =
        (∑ j : Fin m, g (lo j)) + (∑ j : Fin m, g (hi j)) := by
      have hbij : ∑ i : Fin (2 * m), g i = ∑ i : Fin (m + m), g ⟨i.1, by omega⟩ :=
        Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (m + m) → ℕ) h))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        congr 1; ext; simp [hi]
    rw [h1, Finset.sum_add_distrib]
  have hulo : ∀ j : Fin m, uFull u (lo j) = u j := fun j => by
    unfold uFull; simp [lo]
  have huhi : ∀ j : Fin m, uFull u (hi j) = -u j := fun j => by
    unfold uFull
    have hnot : ¬ (j.1 + m < m) := by omega
    simp only [hi, hnot, dite_false]
    congr 1; ext; simp
  have hvec : ∑ i ∈ A, uFull u i = ∑ j ∈ J, σ j • u j := by
    have h1 : ∑ i ∈ A, uFull u i = ∑ i : Fin (2 * m), if i ∈ A then uFull u i else 0 := by
      rw [← Finset.sum_filter]; simp
    have h2 : ∑ j ∈ J, σ j • u j = ∑ j : Fin m, if j ∈ J then σ j • u j else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [h1, h2, hsplit_sum (M := Rn d)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hulo j, huhi j]
    by_cases h1A : lo j ∈ A <;> by_cases h2A : hi j ∈ A <;>
      simp [J, σ, h1A, h2A]
  -- Exact pair counts for cardinality & parity
  let B : Finset (Fin m) := Finset.univ.filter fun j => lo j ∈ A ∧ hi j ∈ A
  let N : Finset (Fin m) := Finset.univ.filter fun j => lo j ∉ A ∧ hi j ∉ A
  have hcardA : A.card = J.card + 2 * B.card := by
    have h1 : A.card = ∑ i : Fin (2 * m), if i ∈ A then 1 else 0 := by simp
    have hJ : J.card = ∑ j : Fin m, if j ∈ J then 1 else 0 := by simp
    have hB : B.card = ∑ j : Fin m, if j ∈ B then 1 else 0 := by simp
    rw [h1, hJ, hB, hsplit_sum (M := ℕ), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1A : lo j ∈ A <;> by_cases h2A : hi j ∈ A <;> simp [J, B, h1A, h2A]
  have hcardComp : 2 * m - A.card = J.card + 2 * N.card := by
    have htot : A.card + (J.card + 2 * N.card) = 2 * m := by
      have h1 : A.card = ∑ i : Fin (2 * m), if i ∈ A then 1 else 0 := by simp
      have hJ : J.card = ∑ j : Fin m, if j ∈ J then 1 else 0 := by simp
      have hN : N.card = ∑ j : Fin m, if j ∈ N then 1 else 0 := by simp
      have h2m : 2 * m = ∑ _j : Fin m, 2 := by simp [mul_comm]
      rw [h1, hJ, hN, hsplit_sum (M := ℕ), Finset.mul_sum]
      conv_rhs => rw [h2m]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1A : lo j ∈ A <;> by_cases h2A : hi j ∈ A <;> simp [J, N, h1A, h2A]
    omega
  have hJ_le_m : J.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ J
  exact ⟨J, σ, hσ, hvec, by omega, by omega, hJ_le_m, by omega⟩

/-- Exact Pythagorean norm-squared identity for subset sums of lifted star vectors. -/
private lemma norm_sq_sum_starVec {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0) (A : Finset (Fin (2 * m))) :
    ‖∑ i ∈ A, starVec hd p u i‖ ^ 2 =
      (A.card : ℝ) ^ 2 * (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2 +
      (1 - (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2) * ‖∑ i ∈ A, uFull u i‖ ^ 2 := by
  set ck : ℝ := ((2 * m : ℕ) : ℝ) ^ (p - 1)
  have hck0 : 0 < ck := ck_pos hm p
  have hck1 : ck < 1 := ck_lt_one hm hp2
  have h1m : 0 ≤ 1 - ck ^ 2 := by nlinarith
  have hsum : ∑ i ∈ A, starVec hd p u i =
      ((A.card : ℝ) * ck) • eLast d hd + Real.sqrt (1 - ck ^ 2) • ∑ i ∈ A, uFull u i := by
    unfold starVec
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, ck]
  have horth_sum : ⟪eLast d hd, ∑ i ∈ A, uFull u i⟫_ℝ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, inner_uFull_eLast hd horth i]
  rw [hsum, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hck0.le),
    abs_of_nonneg (Real.sqrt_nonneg _), norm_eLast d hd, mul_one,
    real_inner_smul_left, real_inner_smul_right, horth_sum,
    mul_pow, mul_pow, Real.sq_sqrt h1m]
  ring

/-- Helper lifting any single-source equal-mass globally optimal branching point of degree `D`
to lower bounds on both `maxEqualMassBranchingDeg d p` and `maxBranchingDeg d p`. -/
private lemma star_le_maxDegrees {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    {μ : Rn d →₀ ℝ} {Tstar : GSNetwork d}
    (hSS : IsSingleSource μ) (hGlob : IsGlobalMinimizer Tstar μ p)
    (hBr : IsBranchingPoint Tstar μ 0) (hEq : HasEqualOutMasses Tstar 0) :
    Tstar.deg 0 ≤ maxEqualMassBranchingDeg d p ∧ Tstar.deg 0 ≤ maxBranchingDeg d p := by
  have hbdd_eq : BddAbove (achievedEqualMassDegrees d p) :=
    (theorem1_single_source_equal_mass_deg_bound_proof d hd p hp1 hp2).2.1
  have hbdd_all : BddAbove (achievedBranchingDegrees d p) :=
    (theorem1_general_deg_bound_proof d hd p hp1 hp2).2.1
  have hmem_eq : Tstar.deg 0 ∈ achievedEqualMassDegrees d p :=
    ⟨μ, Tstar, 0, hSS, hGlob, hBr, hEq, rfl⟩
  have hmem_all : Tstar.deg 0 ∈ achievedBranchingDegrees d p :=
    ⟨μ, Tstar, 0, hGlob, hBr, rfl⟩
  exact ⟨le_csSup hbdd_eq hmem_eq, le_csSup hbdd_all hmem_all⟩

/-! ### 2. Elementary Analytic Inequalities for Theorem 2 & Proposition 4b -/

/-- `z^α * log(1 / z) ≤ 1 / (e * α)` for all `α > 0` and `0 < z ≤ 1`. -/
private lemma rpow_mul_log_inv_le {α z : ℝ} (hα : 0 < α) (hz0 : 0 < z) (_hz1 : z ≤ 1) :
    z ^ α * Real.log (1 / z) ≤ 1 / (Real.exp 1 * α) := by
  set t : ℝ := α * Real.log (1 / z)
  have ht_exp : t ≤ Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1); linarith
  have hmul := mul_le_mul_of_nonneg_right ht_exp (Real.exp_pos (-t)).le
  rw [← Real.exp_add, show t - 1 + -t = -1 by ring, Real.exp_neg (1 : ℝ), ← one_div] at hmul
  have hexp_nt : Real.exp (-t) = z ^ α := by
    dsimp only [t]
    rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.rpow_def_of_pos hz0, mul_comm]
  rw [hexp_nt] at hmul
  have h1 : α * (z ^ α * Real.log (1 / z)) ≤ 1 / Real.exp 1 := by
    dsimp only [t] at hmul; linarith
  have h2 : z ^ α * Real.log (1 / z) ≤ (1 / Real.exp 1) / α := (le_div_iff₀ hα).mpr (by linarith)
  rwa [div_div] at h2

/-- Elementary AM–GM: `2 * √y ≤ δ + y / δ` for `δ > 0`, `y ≥ 0`. -/
private lemma two_mul_sqrt_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    2 * Real.sqrt y ≤ δ + y / δ := by
  have hsq : 0 ≤ (δ - Real.sqrt y) ^ 2 := sq_nonneg _
  have h2 : (δ - Real.sqrt y) ^ 2 = δ ^ 2 - 2 * δ * Real.sqrt y + y := by
    rw [sub_sq, Real.sq_sqrt hy]
  have h3 : 2 * δ * Real.sqrt y ≤ δ ^ 2 + y := by linarith
  have h4 : δ * (2 * Real.sqrt y) ≤ δ * (δ + y / δ) := by
    have : δ * (δ + y / δ) = δ ^ 2 + y := by field_simp [hδ.ne']
    linarith
  exact le_of_mul_le_mul_left h4 hδ

/-- Concavity inequality `(1 - x)^α ≤ 1 - α * x` for `α ∈ (0, 1)`, `x ∈ [0, 1]`. -/
private lemma one_sub_rpow_le {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ α ≤ 1 - α * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
    (by linarith : 0 ≤ 1 - x) zero_le_one (by ring : α + (1 - α) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

/-- Monotonicity of `t ↦ t^2 * log (e * k / t) + t^2 + 3 * t` on `[1, k]`. -/
private lemma mono_s_xs {k : ℝ} (hk : 2 ≤ k) :
    MonotoneOn (fun t : ℝ => t * (t * Real.log (Real.exp 1 * k / t) + t + 3)) (Set.Icc 1 k) := by
  let f : ℝ → ℝ := fun t => t * (t * Real.log (Real.exp 1 * k / t) + t + 3)
  have hf_eq : ∀ t : ℝ, 0 < t → f t = t ^ 2 * (2 + Real.log k - Real.log t) + 3 * t := fun t ht => by
    dsimp only [f]
    have hlog : Real.log (Real.exp 1 * k / t) = 1 + Real.log k - Real.log t := by
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul (Real.exp_pos 1).ne' (by linarith),
        Real.log_exp]
    rw [hlog]; ring
  have hderiv : ∀ t ∈ interior (Set.Icc (1 : ℝ) k),
      HasDerivAt f (t * (3 + 2 * Real.log k - 2 * Real.log t) + 3) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * (2 + Real.log k - Real.log s) + 3 * s)
        (t * (3 + 2 * Real.log k - 2 * Real.log t) + 3) t := by
      have da : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have db : HasDerivAt (fun s : ℝ => 2 + Real.log k - Real.log s) (-t⁻¹) t := by
        have h1 : HasDerivAt (fun s : ℝ => 2 + Real.log k - Real.log s) (0 - t⁻¹) t :=
          (hasDerivAt_const t (2 + Real.log k)).sub (Real.hasDerivAt_log ht0.ne')
        rwa [zero_sub] at h1
      have dc : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
        have h1 : HasDerivAt (fun s : ℝ => 3 * s) (3 * 1) t :=
          (hasDerivAt_id t).const_mul (3 : ℝ)
        rwa [mul_one] at h1
      have dprod := (da.mul db).add dc
      convert dprod using 1
      field_simp [ht0.ne']; ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0] with s hs
    exact hf_eq s hs
  have hcont : ContinuousOn f (Set.Icc 1 k) := by
    have hcont' : ContinuousOn (fun t : ℝ => t ^ 2 * (2 + Real.log k - Real.log t) + 3 * t)
        (Set.Icc 1 k) := by
      refine ContinuousOn.add (ContinuousOn.mul (continuousOn_pow 2) ?_)
        (continuousOn_const.mul continuousOn_id)
      exact continuousOn_const.sub (Real.continuousOn_log.mono fun t ht =>
        (show 0 < t by linarith [ht.1]).ne')
    exact hcont'.congr fun t ht => hf_eq t (by linarith [ht.1])
  refine monotoneOn_of_deriv_nonneg (convex_Icc 1 k) hcont
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hderiv t ht).deriv]
  rw [interior_Icc] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hlog_le : Real.log t ≤ Real.log k := Real.log_le_log ht0 ht.2.le
  nlinarith

/-! ### 3. Theorem 2: Matching Global Single-Source Lower Bound (Eq. (4)) -/

/-- Case 1 analytic bounds for Theorem 2 (`s ∈ [2, k / 2]` and `s' = 1` for `s ∈ [3, k / 2]`). -/
private lemma t2_case1_bounds {p n k δ Cδ c0 Kp ctilde s1 : ℝ}
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hn_pos : 0 < n) (hk_pos : 0 < k)
    (hδ_def : δ = ((2 : ℝ) ^ (2 * p - 1) - 1) / 4)
    (hCδ_pos : 0 < Cδ)
    (hc0_le_left : c0 ≤ 2 * δ / (2 : ℝ) ^ (2 * p - 1))
    (hc0_le_right : c0 ≤ (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) / 2)
    (hKp_def : Kp = 7 / 2 + 1 / (2 * Real.exp 1 * (1 - p)))
    (hct_le : ctilde ≤ c0 / (Cδ * Kp))
    (hs1_def : s1 = (2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p))))) ^ (1 / (2 * p - 1)))
    (hs1_ratio : (s1 / k) ^ (2 * (1 - p)) ≤ δ / (2 : ℝ) ^ (2 * p - 1))
    (hk_pow_lt : k ^ (2 * (1 - p)) < ctilde * n) :
    (∀ s : ℝ, 2 ≤ s → s ≤ k / 2 →
      (1 + δ) * s + Cδ * (s * (s * Real.log (Real.exp 1 * k / s) + s + 3)) / n <
        s ^ (2 * p) - s ^ 2 * k ^ (-(2 * (1 - p)))) ∧
    (∀ s : ℝ, 3 ≤ s → s ≤ k / 2 →
      1 < s ^ (2 * p) - s ^ 2 * k ^ (-(2 * (1 - p)))) := by
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have h2_1mp_pos : 0 < 2 * (1 - p) := by linarith
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * p - 1) := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2p1_pos
  have h2neg_lt1 : (2 : ℝ) ^ (-(2 * (1 - p))) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -(2 * (1 - p)) < 0 by linarith)
  have hδ_pos : 0 < δ := by linarith
  have hKp_pos : 0 < Kp := by rw [hKp_def]; positivity
  have hs1_base_gt2 : 2 < 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) := by
    rw [lt_div_iff₀ (by linarith)]
    have h2n_pos : 0 < (2 : ℝ) ^ (-(2 * (1 - p))) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hs1_gt1 : 1 < s1 := by
    rw [hs1_def]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hs1_pos : 0 < s1 := by linarith
  have hM_fact : ∀ s : ℝ, 0 < s →
      s ^ (2 * p) - s ^ 2 * k ^ (-(2 * (1 - p))) =
        s ^ (2 * p) * (1 - (s / k) ^ (2 * (1 - p))) := by
    intro s hs
    have hterm : s ^ (2 * p) * (s / k) ^ (2 * (1 - p)) = s ^ 2 * k ^ (-(2 * (1 - p))) := by
      rw [Real.div_rpow hs.le hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv,
        ← mul_assoc, ← Real.rpow_add hs, show 2 * p + 2 * (1 - p) = (2 : ℕ) by push_cast; ring,
        Real.rpow_natCast]
    linarith
  constructor
  · intro s hs2 hsk2
    have hs_pos : 0 < s := by linarith
    have hM_sub : c0 * s ^ (2 * p) ≤ (s ^ (2 * p) - s ^ 2 * k ^ (-(2 * (1 - p)))) - (1 + δ) * s := by
      rw [hM_fact s hs_pos]
      have hs_eq : (1 + δ) * s = s ^ (2 * p) * ((1 + δ) * s ^ (1 - 2 * p)) := by
        have h1 : s ^ (2 * p) * s ^ (1 - 2 * p) = s := by
          rw [← Real.rpow_add hs_pos, show 2 * p + (1 - 2 * p) = 1 by ring, Real.rpow_one]
        calc (1 + δ) * s = (1 + δ) * (s ^ (2 * p) * s ^ (1 - 2 * p)) := by rw [h1]
          _ = s ^ (2 * p) * ((1 + δ) * s ^ (1 - 2 * p)) := by ring
      rw [hs_eq, ← mul_sub]
      suffices hcoeff : c0 ≤ 1 - (s / k) ^ (2 * (1 - p)) - (1 + δ) * s ^ (1 - 2 * p) by
        calc c0 * s ^ (2 * p) = s ^ (2 * p) * c0 := by ring
          _ ≤ s ^ (2 * p) * (1 - (s / k) ^ (2 * (1 - p)) - (1 + δ) * s ^ (1 - 2 * p)) :=
            mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg hs_pos.le _)
      by_cases hss1 : s ≤ s1
      · have hr1 : (s / k) ^ (2 * (1 - p)) ≤ δ / (2 : ℝ) ^ (2 * p - 1) :=
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hss1 hk_pos.le) h2_1mp_pos.le).trans hs1_ratio
        have hr2 : (1 + δ) * s ^ (1 - 2 * p) ≤ (1 + δ) / (2 : ℝ) ^ (2 * p - 1) := by
          have hs_neg : s ^ (1 - 2 * p) ≤ (2 : ℝ) ^ (-(2 * p - 1)) := by
            rw [show 1 - 2 * p = -(2 * p - 1) by ring, Real.rpow_neg hs_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hs2 h2p1_pos.le)
          rw [Real.rpow_neg (by norm_num), ← one_div] at hs_neg
          calc (1 + δ) * s ^ (1 - 2 * p) ≤ (1 + δ) * (1 / (2 : ℝ) ^ (2 * p - 1)) :=
                mul_le_mul_of_nonneg_left hs_neg (by linarith)
            _ = (1 + δ) / (2 : ℝ) ^ (2 * p - 1) := by ring
        have hδ_id : 1 - (1 + δ) / (2 : ℝ) ^ (2 * p - 1) = 3 * δ / (2 : ℝ) ^ (2 * p - 1) := by
          have h2p_ne : (2 : ℝ) ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          rw [hδ_def]; field_simp [h2p_ne]; ring
        linarith [show 3 * δ / (2 : ℝ) ^ (2 * p - 1) - δ / (2 : ℝ) ^ (2 * p - 1) =
          2 * δ / (2 : ℝ) ^ (2 * p - 1) by ring]
      · push Not at hss1
        have hr1 : (s / k) ^ (2 * (1 - p)) ≤ (2 : ℝ) ^ (-(2 * (1 - p))) := by
          have hle_half : s / k ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
          calc (s / k) ^ (2 * (1 - p)) ≤ (1 / 2 : ℝ) ^ (2 * (1 - p)) :=
                Real.rpow_le_rpow (by positivity) hle_half h2_1mp_pos.le
            _ = (2 : ℝ) ^ (-(2 * (1 - p))) := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        have hr2 : (1 + δ) * s ^ (1 - 2 * p) ≤ (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) / 2 := by
          have hs_neg : s ^ (1 - 2 * p) ≤ s1 ^ (-(2 * p - 1)) := by
            rw [show 1 - 2 * p = -(2 * p - 1) by ring, Real.rpow_neg hs_pos.le, Real.rpow_neg hs1_pos.le]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hs1_pos.le hss1.le h2p1_pos.le)
          have hs1_pow : s1 ^ (2 * p - 1) = 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) := by
            rw [hs1_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2p1_pos.ne', Real.rpow_one]
          rw [Real.rpow_neg hs1_pos.le, hs1_pow, inv_div] at hs_neg
          calc (1 + δ) * s ^ (1 - 2 * p)
              ≤ (1 + δ) * ((1 - (2 : ℝ) ^ (-(2 * (1 - p)))) / (2 * (1 + δ))) :=
                mul_le_mul_of_nonneg_left hs_neg (by linarith)
            _ = (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) / 2 := by
                field_simp [(show 1 + δ ≠ 0 by linarith)]
        linarith
    have hxs_le : s * Real.log (Real.exp 1 * k / s) + s + 3 ≤ s * (7 / 2 + Real.log (1 / (s / k))) := by
      have hlog : Real.log (Real.exp 1 * k / s) = 1 + Real.log (1 / (s / k)) := by
        rw [one_div_div, Real.log_div (by positivity) hs_pos.ne',
          Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp,
          Real.log_div hk_pos.ne' hs_pos.ne']
        ring
      rw [hlog]
      have hid : s * (1 + Real.log (1 / (s / k))) + s + 3 =
          s * (7 / 2 + Real.log (1 / (s / k))) - (3 / 2 * s - 3) := by ring
      linarith
    set z : ℝ := s / k
    have hz0 : 0 < z := div_pos hs_pos hk_pos
    have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one hk_pos]; linarith
    have hz_log : z ^ (2 * (1 - p)) * (7 / 2 + Real.log (1 / z)) ≤ Kp := by
      have hz_pow_le1 : z ^ (2 * (1 - p)) ≤ 1 := Real.rpow_le_one hz0.le hz1 h2_1mp_pos.le
      have hmax := rpow_mul_log_inv_le h2_1mp_pos hz0 hz1
      rw [hKp_def, mul_add]
      have h1 : 1 / (Real.exp 1 * (2 * (1 - p))) = 1 / (2 * Real.exp 1 * (1 - p)) := by ring
      linarith
    have hprod_eq : s * (s * (7 / 2 + Real.log (1 / z))) =
        k ^ (2 * (1 - p)) * (z ^ (2 * (1 - p)) * (7 / 2 + Real.log (1 / z))) * s ^ (2 * p) := by
      have hzk : k ^ (2 * (1 - p)) * z ^ (2 * (1 - p)) = s ^ (2 * (1 - p)) := by
        dsimp only [z]; rw [← Real.mul_rpow hk_pos.le hz0.le, mul_div_cancel₀ _ hk_pos.ne']
      have hs_sq : s ^ (2 * (1 - p)) * s ^ (2 * p) = s * s := by
        rw [← Real.rpow_add hs_pos, show 2 * (1 - p) + 2 * p = (2 : ℕ) by push_cast; ring,
          Real.rpow_natCast, sq]
      calc s * (s * (7 / 2 + Real.log (1 / z))) = (s * s) * (7 / 2 + Real.log (1 / z)) := by ring
        _ = (k ^ (2 * (1 - p)) * z ^ (2 * (1 - p)) * s ^ (2 * p)) * (7 / 2 + Real.log (1 / z)) := by
            rw [hzk, hs_sq]
        _ = k ^ (2 * (1 - p)) * (z ^ (2 * (1 - p)) * (7 / 2 + Real.log (1 / z))) * s ^ (2 * p) := by
            ring
    have hsecond_lt : Cδ * (s * (s * Real.log (Real.exp 1 * k / s) + s + 3)) / n < c0 * s ^ (2 * p) := by
      have h1 : s * (s * Real.log (Real.exp 1 * k / s) + s + 3) ≤ k ^ (2 * (1 - p)) * Kp * s ^ (2 * p) := by
        calc s * (s * Real.log (Real.exp 1 * k / s) + s + 3)
            ≤ s * (s * (7 / 2 + Real.log (1 / z))) := mul_le_mul_of_nonneg_left hxs_le hs_pos.le
          _ = k ^ (2 * (1 - p)) * (z ^ (2 * (1 - p)) * (7 / 2 + Real.log (1 / z))) * s ^ (2 * p) := hprod_eq
          _ ≤ k ^ (2 * (1 - p)) * Kp * s ^ (2 * p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hz_log (Real.rpow_nonneg hk_pos.le _))
                (Real.rpow_nonneg hs_pos.le _)
      have hkn : Cδ * Kp * k ^ (2 * (1 - p)) < c0 * n := by
        have hlt := mul_lt_mul_of_pos_left hk_pow_lt (mul_pos hCδ_pos hKp_pos)
        have hle : Cδ * Kp * (ctilde * n) ≤ c0 * n := by
          have : Cδ * Kp * ctilde ≤ c0 := by
            have := (le_div_iff₀ (mul_pos hCδ_pos hKp_pos)).mp hct_le; linarith
          calc Cδ * Kp * (ctilde * n) = (Cδ * Kp * ctilde) * n := by ring
            _ ≤ c0 * n := mul_le_mul_of_nonneg_right this hn_pos.le
        linarith
      calc Cδ * (s * (s * Real.log (Real.exp 1 * k / s) + s + 3)) / n
          ≤ Cδ * (k ^ (2 * (1 - p)) * Kp * s ^ (2 * p)) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCδ_pos.le) hn_pos.le
        _ = (Cδ * Kp * k ^ (2 * (1 - p)) / n) * s ^ (2 * p) := by ring
        _ < c0 * s ^ (2 * p) :=
            mul_lt_mul_of_pos_right ((div_lt_iff₀ hn_pos).mpr hkn) (Real.rpow_pos_of_pos hs_pos _)
    linarith
  · intro s hs3 hsk2
    have hs_pos : 0 < s := by linarith
    rw [hM_fact s hs_pos]
    by_cases hss1 : s ≤ s1
    · have h3p : (3 : ℝ) < s ^ (2 * p) := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ < (3 : ℝ) ^ (2 * p) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          _ ≤ s ^ (2 * p) := Real.rpow_le_rpow (by norm_num) hs3 (by linarith)
      have hr1 : (s / k) ^ (2 * (1 - p)) < 1 / 4 := by
        have hle : (s / k) ^ (2 * (1 - p)) ≤ δ / (2 : ℝ) ^ (2 * p - 1) :=
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hss1 hk_pos.le) h2_1mp_pos.le).trans hs1_ratio
        have hlt : δ / (2 : ℝ) ^ (2 * p - 1) < 1 / 4 := by
          rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
          linarith
        linarith
      calc (1 : ℝ) < 3 * (3 / 4) := by norm_num
        _ ≤ s ^ (2 * p) * (1 - (s / k) ^ (2 * (1 - p))) :=
            mul_le_mul h3p.le (by linarith) (by norm_num) (Real.rpow_nonneg hs_pos.le _)
    · push Not at hss1
      have hsp_ge : 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) ≤ s ^ (2 * p) := by
        have hs1_pow : s1 ^ (2 * p - 1) = 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) := by
          rw [hs1_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2p1_pos.ne', Real.rpow_one]
        calc 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) = s1 ^ (2 * p - 1) := hs1_pow.symm
          _ ≤ s1 ^ (2 * p) := Real.rpow_le_rpow_of_exponent_le hs1_gt1.le (by linarith)
          _ ≤ s ^ (2 * p) := Real.rpow_le_rpow hs1_pos.le hss1.le (by linarith)
      have hr1 : (s / k) ^ (2 * (1 - p)) ≤ (2 : ℝ) ^ (-(2 * (1 - p))) := by
        have hle_half : s / k ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
        calc (s / k) ^ (2 * (1 - p)) ≤ (1 / 2 : ℝ) ^ (2 * (1 - p)) :=
              Real.rpow_le_rpow (by positivity) hle_half h2_1mp_pos.le
          _ = (2 : ℝ) ^ (-(2 * (1 - p))) := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      have hfac_pos : 0 < 1 - (2 : ℝ) ^ (-(2 * (1 - p))) := by linarith
      have hmul := mul_le_mul hsp_ge
        (show 1 - (2 : ℝ) ^ (-(2 * (1 - p))) ≤ 1 - (s / k) ^ (2 * (1 - p)) by linarith)
        hfac_pos.le (Real.rpow_nonneg hs_pos.le _)
      rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
      linarith

/-- Case 2 analytic bounds for Theorem 2 (complement size `t = k - s ∈ [1, k / 2]`). -/
private lemma t2_case2_bounds {p n k δ Cδ c1 K' ctilde : ℝ}
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hn_pos : 0 < n) (hk_pos : 0 < k)
    (hCδ_pos : 0 < Cδ)
    (hc1_def : c1 = 2 * (1 - p) / (2 : ℝ) ^ (2 * p))
    (hK'_def : K' = 7 / 2 + 1 / Real.exp 1)
    (hct_le : ctilde ≤ c1 / (2 * Cδ * K'))
    (hc1_gt : 2 * (1 + δ) < c1 * k ^ (2 * p - 1))
    (hk_pow_lt : k ^ (2 * (1 - p)) < ctilde * n) :
    (∀ t : ℝ, 1 ≤ t → t ≤ k / 2 →
      c1 * k ^ (2 * p - 1) * t ≤
        (k - t) ^ (2 * p) - (k - t) ^ 2 * k ^ (-(2 * (1 - p)))) ∧
    (∀ t : ℝ, 2 ≤ t → t ≤ k / 2 →
      (1 + δ) * t + Cδ * (t * (t * Real.log (Real.exp 1 * k / t) + t + 3)) / n <
        c1 * k ^ (2 * p - 1) * t) := by
  have h2_1mp_pos : 0 < 2 * (1 - p) := by linarith
  have h2_1mp_lt1 : 2 * (1 - p) < 1 := by linarith
  have hK'_pos : 0 < K' := by rw [hK'_def]; positivity
  constructor
  · intro t ht1 htk2
    have hs_ge : k / 2 ≤ k - t := by linarith
    have hs_pos : 0 < k - t := by linarith
    have hM_fact : (k - t) ^ (2 * p) - (k - t) ^ 2 * k ^ (-(2 * (1 - p))) =
        (k - t) ^ (2 * p) * (1 - ((k - t) / k) ^ (2 * (1 - p))) := by
      have hterm : (k - t) ^ (2 * p) * ((k - t) / k) ^ (2 * (1 - p)) =
          (k - t) ^ 2 * k ^ (-(2 * (1 - p))) := by
        rw [Real.div_rpow hs_pos.le hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv,
          ← mul_assoc, ← Real.rpow_add hs_pos, show 2 * p + 2 * (1 - p) = (2 : ℕ) by push_cast; ring,
          Real.rpow_natCast]
      linarith
    rw [hM_fact]
    have hconc : ((k - t) / k) ^ (2 * (1 - p)) ≤ 1 - 2 * (1 - p) * (t / k) := by
      have hrew : (k - t) / k = 1 - t / k := by field_simp [hk_pos.ne']
      rw [hrew]
      exact one_sub_rpow_le h2_1mp_pos h2_1mp_lt1 (by positivity) (by rw [div_le_one hk_pos]; linarith)
    have hpow : (k / 2) ^ (2 * p) ≤ (k - t) ^ (2 * p) :=
      Real.rpow_le_rpow (by positivity) hs_ge (by linarith)
    have h1 := mul_le_mul hpow
      (show 2 * (1 - p) * (t / k) ≤ 1 - ((k - t) / k) ^ (2 * (1 - p)) by linarith)
      (by positivity) (Real.rpow_nonneg hs_pos.le _)
    have hident : (k / 2) ^ (2 * p) * (2 * (1 - p) * (t / k)) = c1 * k ^ (2 * p - 1) * t := by
      rw [hc1_def, Real.div_rpow hk_pos.le (by norm_num), Real.rpow_sub hk_pos, Real.rpow_one]
      field_simp [hk_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * p)).ne']
    linarith
  · intro t ht2 htk2
    have ht_pos : 0 < t := by linarith
    have hfirst : (1 + δ) * t < (c1 / 2) * k ^ (2 * p - 1) * t := by
      have h1 : 1 + δ < (c1 / 2) * k ^ (2 * p - 1) := by linarith
      exact mul_lt_mul_of_pos_right h1 ht_pos
    have hxt_le : t * Real.log (Real.exp 1 * k / t) + t + 3 ≤ t * (7 / 2 + Real.log (1 / (t / k))) := by
      have hlog : Real.log (Real.exp 1 * k / t) = 1 + Real.log (1 / (t / k)) := by
        rw [one_div_div, Real.log_div (by positivity) ht_pos.ne',
          Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp,
          Real.log_div hk_pos.ne' ht_pos.ne']
        ring
      rw [hlog]
      have hid : t * (1 + Real.log (1 / (t / k))) + t + 3 =
          t * (7 / 2 + Real.log (1 / (t / k))) - (3 / 2 * t - 3) := by ring
      linarith
    set z : ℝ := t / k
    have hz0 : 0 < z := div_pos ht_pos hk_pos
    have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one hk_pos]; linarith
    have hz_log : z * (7 / 2 + Real.log (1 / z)) ≤ K' := by
      have hmax := rpow_mul_log_inv_le zero_lt_one hz0 hz1
      rw [Real.rpow_one, mul_one] at hmax
      rw [hK'_def, mul_add]; linarith
    have hprod_eq : t * (t * (7 / 2 + Real.log (1 / z))) =
        k ^ (2 * (1 - p)) * (z * (7 / 2 + Real.log (1 / z))) * (k ^ (2 * p - 1) * t) := by
      have hk_split : k ^ (2 * (1 - p)) * k ^ (2 * p - 1) = k := by
        rw [← Real.rpow_add hk_pos, show 2 * (1 - p) + (2 * p - 1) = 1 by ring, Real.rpow_one]
      have hzk : k * z = t := mul_div_cancel₀ t hk_pos.ne'
      calc t * (t * (7 / 2 + Real.log (1 / z)))
          = (k * z) * (7 / 2 + Real.log (1 / z)) * t := by rw [hzk]; ring
        _ = (k ^ (2 * (1 - p)) * k ^ (2 * p - 1)) * z * (7 / 2 + Real.log (1 / z)) * t := by
            rw [hk_split]
        _ = k ^ (2 * (1 - p)) * (z * (7 / 2 + Real.log (1 / z))) * (k ^ (2 * p - 1) * t) := by
            ring
    have hsecond : Cδ * (t * (t * Real.log (Real.exp 1 * k / t) + t + 3)) / n <
        (c1 / 2) * k ^ (2 * p - 1) * t := by
      have h1 : t * (t * Real.log (Real.exp 1 * k / t) + t + 3) ≤
          k ^ (2 * (1 - p)) * K' * (k ^ (2 * p - 1) * t) := by
        calc t * (t * Real.log (Real.exp 1 * k / t) + t + 3)
            ≤ t * (t * (7 / 2 + Real.log (1 / z))) := mul_le_mul_of_nonneg_left hxt_le ht_pos.le
          _ = k ^ (2 * (1 - p)) * (z * (7 / 2 + Real.log (1 / z))) * (k ^ (2 * p - 1) * t) := hprod_eq
          _ ≤ k ^ (2 * (1 - p)) * K' * (k ^ (2 * p - 1) * t) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hz_log (Real.rpow_nonneg hk_pos.le _))
                (by positivity)
      have hkn : Cδ * K' * k ^ (2 * (1 - p)) < (c1 / 2) * n := by
        have hlt := mul_lt_mul_of_pos_left hk_pow_lt (mul_pos hCδ_pos hK'_pos)
        have hle : Cδ * K' * (ctilde * n) ≤ (c1 / 2) * n := by
          have : Cδ * K' * ctilde ≤ c1 / 2 := by
            have := (le_div_iff₀ (by positivity : 0 < 2 * Cδ * K')).mp hct_le; linarith
          calc Cδ * K' * (ctilde * n) = (Cδ * K' * ctilde) * n := by ring
            _ ≤ (c1 / 2) * n := mul_le_mul_of_nonneg_right this hn_pos.le
        linarith
      calc Cδ * (t * (t * Real.log (Real.exp 1 * k / t) + t + 3)) / n
          ≤ Cδ * (k ^ (2 * (1 - p)) * K' * (k ^ (2 * p - 1) * t)) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCδ_pos.le) hn_pos.le
        _ = (Cδ * K' * k ^ (2 * (1 - p)) / n) * (k ^ (2 * p - 1) * t) := by ring
        _ < (c1 / 2) * (k ^ (2 * p - 1) * t) :=
            mul_lt_mul_of_pos_right ((div_lt_iff₀ hn_pos).mpr hkn) (by positivity)
        _ = (c1 / 2) * k ^ (2 * p - 1) * t := by ring
    linarith

/-- Verification of injectivity and strict calibration condition `(S)` for Theorem 2. -/
private lemma t2_verify_calibration {d m : ℕ} (hd2 : 2 ≤ d) (hm_ge2 : 2 ≤ m)
    {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    {u : Fin m → Rn d} (hu_norm : ∀ j, ‖u j‖ = 1) (hu_orth : ∀ j, ⟪u j, eLast d hd2⟫_ℝ = 0)
    {B' : ℝ → ℝ}
    (hB'_bound : ∀ (J : Finset (Fin m)), 2 ≤ J.card → ∀ (σ : Fin m → ℝ), (∀ j, |σ j| = 1) →
      ‖∑ j ∈ J, σ j • u j‖ ^ 2 < B' (J.card : ℝ))
    (hB'_mono : MonotoneOn B' (Set.Icc 1 ((2 * m : ℕ) : ℝ)))
    {c1 : ℝ} (hc1_pos : 0 < c1) (hc1_gt1 : 1 < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1))
    (hCase1_B' : ∀ s : ℝ, 2 ≤ s → s ≤ ((2 * m : ℕ) : ℝ) / 2 →
      B' s < s ^ (2 * p) - s ^ 2 * (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2)
    (hCase1_one : ∀ s : ℝ, 3 ≤ s → s ≤ ((2 * m : ℕ) : ℝ) / 2 →
      1 < s ^ (2 * p) - s ^ 2 * (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2)
    (hCase2_M : ∀ t : ℝ, 1 ≤ t → t ≤ ((2 * m : ℕ) : ℝ) / 2 →
      c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * t ≤
        (((2 * m : ℕ) : ℝ) - t) ^ (2 * p) -
          (((2 * m : ℕ) : ℝ) - t) ^ 2 * (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2)
    (hCase2_B' : ∀ t : ℝ, 2 ≤ t → t ≤ ((2 * m : ℕ) : ℝ) / 2 →
      B' t < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * t) :
    Function.Injective (starVec hd2 p u) ∧
    (∀ A : Finset (Fin (2 * m)), 2 ≤ A.card → A.card ≤ 2 * m - 1 →
      ‖∑ i ∈ A, starVec hd2 p u i‖ < (A.card : ℝ) ^ p) := by
  have h2_1mp_pos : 0 < 2 * (1 - p) := by linarith
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  set ck : ℝ := ((2 * m : ℕ) : ℝ) ^ (p - 1)
  have hck0 : 0 < ck := ck_pos (by omega : 1 ≤ m) p
  have hck1 : ck < 1 := ck_lt_one (by omega : 1 ≤ m) hp2
  have hck_sq : ck ^ 2 = ((2 * m : ℕ) : ℝ) ^ (-(2 * (1 - p))) := by
    dsimp only [ck]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    congr 1; push_cast; ring
  have hck_sq_lt1 : ck ^ 2 < 1 := by
    have hlt := mul_lt_mul hck1 hck1.le hck0 zero_le_one
    rw [← sq, mul_one] at hlt; exact hlt
  let M : ℝ → ℝ := fun s => s ^ (2 * p) - s ^ 2 * ck ^ 2
  constructor
  · intro i j hij
    by_contra hne
    have hsk_pos : 0 < Real.sqrt (1 - ck ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hck_sq_lt1)
    have hdiff : starVec hd2 p u i - starVec hd2 p u j =
        Real.sqrt (1 - ck ^ 2) • (uFull u i - uFull u j) := by
      unfold starVec; dsimp only; rw [smul_sub]; abel
    rw [hij, sub_self] at hdiff
    have hueq : uFull u i = uFull u j :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hsk_pos.ne')
    have hsum_norm : ‖∑ r ∈ ({i, j} : Finset (Fin (2 * m))), uFull u r‖ ^ 2 = 4 := by
      rw [Finset.sum_pair hne, hueq, ← two_smul ℝ (uFull u j), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_uFull hu_norm j, mul_one]
      norm_num
    obtain ⟨J, σ, hσ, hvec, hJleA, _, _, hpar⟩ := antipodal_cancel u ({i, j} : Finset (Fin (2 * m)))
    have hA2 : ({i, j} : Finset (Fin (2 * m))).card = 2 := Finset.card_pair hne
    rw [hA2] at hJleA hpar
    have hJ0_or_2 : J.card = 0 ∨ J.card = 2 := by omega
    rcases hJ0_or_2 with hJ0 | hJ2
    · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0
      rw [hvec, hJe, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsum_norm
      linarith
    · have hlt_B' := hB'_bound J (by omega) σ hσ
      rw [← hvec, hsum_norm, hJ2, Nat.cast_ofNat] at hlt_B'
      have hB2_lt_M2 : B' 2 < M 2 := hCase1_B' 2 le_rfl (by
        have : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m by omega)
        linarith)
      have hM2_lt4 : M 2 < 4 := by
        dsimp only [M]
        have h2p_lt4 : (2 : ℝ) ^ (2 * p) < 4 := by
          calc (2 : ℝ) ^ (2 * p) < (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
            _ = 4 := by norm_num
        linarith [sq_nonneg ck]
      linarith
  · intro A hA2 hAk1
    set s : ℕ := A.card
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    suffices hsq : ‖∑ i ∈ A, starVec hd2 p u i‖ ^ 2 < ((s : ℝ) ^ p) ^ 2 by
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hs_pos.le p)] at hsqrt
    rw [norm_sq_sum_starVec hd2 (by omega) hp2 hu_orth A, ← Real.rpow_natCast ((s : ℝ) ^ p) 2,
      ← Real.rpow_mul hs_pos.le, show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
    suffices hgoal : (1 - ck ^ 2) * ‖∑ i ∈ A, uFull u i‖ ^ 2 < M (s : ℝ) by
      dsimp only [M, ck, s] at hgoal ⊢; linarith
    have h1m_lt1 : 1 - ck ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos hck0)
    by_cases hsm : s ≤ m
    · -- Case 1: `2 ≤ s ≤ m = k / 2`
      obtain ⟨J, σ, hσ, hvec, hJle, _, _, hpar⟩ := antipodal_cancel u A
      have hsk2 : (s : ℝ) ≤ ((2 * m : ℕ) : ℝ) / 2 := by
        have h1 : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
        have h2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        linarith
      by_cases hJ0 : J.card = 0
      · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0
        rw [hvec, hJe, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        dsimp only [M]; rw [hck_sq]
        have hterm : (s : ℝ) ^ (2 * p) * ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 * (1 - p)) =
            (s : ℝ) ^ 2 * ((2 * m : ℕ) : ℝ) ^ (-(2 * (1 - p))) := by
          rw [Real.div_rpow hs_pos.le hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv,
            ← mul_assoc, ← Real.rpow_add hs_pos,
            show 2 * p + 2 * (1 - p) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
        have hlt1 : ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 * (1 - p)) < 1 :=
          Real.rpow_lt_one (by positivity) (by rw [div_lt_one hk_pos]; linarith) h2_1mp_pos
        have hpos := mul_pos (Real.rpow_pos_of_pos hs_pos (2 * p))
          (show 0 < 1 - ((s : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 * (1 - p)) by linarith)
        linarith
      · by_cases hJ1 : J.card = 1
        · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hJ1
          have hs3 : 3 ≤ s := by omega
          have hnorm1 : ‖∑ j ∈ ({j₀} : Finset (Fin m)), σ j • u j‖ ^ 2 = 1 := by
            rw [Finset.sum_singleton, norm_smul, Real.norm_eq_abs, hσ j₀, hu_norm j₀]; norm_num
          rw [hvec, hnorm1, mul_one]
          exact lt_trans h1m_lt1 (hCase1_one (s : ℝ) (by exact_mod_cast hs3) hsk2)
        · have hJ2 : 2 ≤ J.card := by omega
          have hlt_B' := hB'_bound J hJ2 σ hσ
          have hmono : B' (J.card : ℝ) ≤ B' (s : ℝ) :=
            hB'_mono ⟨by exact_mod_cast (show 1 ≤ J.card by omega),
                by exact_mod_cast (show J.card ≤ 2 * m by omega)⟩
              ⟨by exact_mod_cast (show 1 ≤ s by omega),
                by exact_mod_cast (show s ≤ 2 * m by omega)⟩
              (by exact_mod_cast hJle)
          have hB's_lt : B' (s : ℝ) < M (s : ℝ) := hCase1_B' (s : ℝ) (by exact_mod_cast hA2) hsk2
          rw [hvec]
          calc (1 - ck ^ 2) * ‖∑ j ∈ J, σ j • u j‖ ^ 2
              ≤ 1 * ‖∑ j ∈ J, σ j • u j‖ ^ 2 := mul_le_mul_of_nonneg_right h1m_lt1.le (sq_nonneg _)
            _ = ‖∑ j ∈ J, σ j • u j‖ ^ 2 := one_mul _
            _ < B' (J.card : ℝ) := hlt_B'
            _ ≤ B' (s : ℝ) := hmono
            _ < M (s : ℝ) := hB's_lt
    · -- Case 2: `m < s ≤ 2*m - 1`, complement `A^c` has size `t = 2*m - s ∈ {1..m-1}`
      let Ac : Finset (Fin (2 * m)) := Finset.univ \ A
      have hAc_sum : ∑ i ∈ A, uFull u i = -(∑ i ∈ Ac, uFull u i) := by
        have htot : (∑ i ∈ Ac, uFull u i) + (∑ i ∈ A, uFull u i) = 0 := by
          dsimp only [Ac]; rw [Finset.sum_sdiff (Finset.subset_univ A)]; exact sum_uFull u
        exact eq_neg_of_add_eq_zero_right htot
      have hAc_card : Ac.card = 2 * m - s := by
        dsimp only [Ac]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      set t : ℕ := 2 * m - s
      have ht1 : 1 ≤ t := by omega
      have htm : t ≤ m := by omega
      have htk2 : (t : ℝ) ≤ ((2 * m : ℕ) : ℝ) / 2 := by
        have h1 : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm
        have h2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        linarith
      have hs_eq_kt : (s : ℝ) = ((2 * m : ℕ) : ℝ) - (t : ℝ) := by
        have : s + t = 2 * m := by omega
        have hcast : (s : ℝ) + (t : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hs_eq_kt, hAc_sum, norm_neg]
      have hM_lb : c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * (t : ℝ) ≤ M (((2 * m : ℕ) : ℝ) - (t : ℝ)) :=
        hCase2_M (t : ℝ) (by exact_mod_cast ht1) htk2
      obtain ⟨J, σ, hσ, hvec, hJle, _, _, _⟩ := antipodal_cancel u Ac
      rw [hAc_card] at hJle
      by_cases hJ0 : J.card = 0
      · have hJe : J = ∅ := Finset.card_eq_zero.mp hJ0
        rw [hvec, hJe, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        have : 0 < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * (t : ℝ) := by positivity
        linarith
      · by_cases hJ1 : J.card = 1
        · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hJ1
          have hnorm1 : ‖∑ j ∈ ({j₀} : Finset (Fin m)), σ j • u j‖ ^ 2 = 1 := by
            rw [Finset.sum_singleton, norm_smul, Real.norm_eq_abs, hσ j₀, hu_norm j₀]; norm_num
          rw [hvec, hnorm1, mul_one]
          have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have hgt1 : 1 < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * (t : ℝ) := by
            calc (1 : ℝ) < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) := hc1_gt1
              _ = c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * 1 := (mul_one _).symm
              _ ≤ c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * (t : ℝ) :=
                  mul_le_mul_of_nonneg_left ht1R (by positivity)
          linarith
        · have hJ2 : 2 ≤ J.card := by omega
          have hlt_B' := hB'_bound J hJ2 σ hσ
          have hmono : B' (J.card : ℝ) ≤ B' (t : ℝ) :=
            hB'_mono ⟨by exact_mod_cast (show 1 ≤ J.card by omega),
                by exact_mod_cast (show J.card ≤ 2 * m by omega)⟩
              ⟨by exact_mod_cast (show 1 ≤ t by omega),
                by exact_mod_cast (show t ≤ 2 * m by omega)⟩
              (by exact_mod_cast hJle)
          have hB't_lt := hCase2_B' (t : ℝ) (by exact_mod_cast (show 2 ≤ t by omega)) htk2
          rw [hvec]
          calc (1 - ck ^ 2) * ‖∑ j ∈ J, σ j • u j‖ ^ 2
              ≤ 1 * ‖∑ j ∈ J, σ j • u j‖ ^ 2 := mul_le_mul_of_nonneg_right h1m_lt1.le (sq_nonneg _)
            _ = ‖∑ j ∈ J, σ j • u j‖ ^ 2 := one_mul _
            _ < B' (J.card : ℝ) := hlt_B'
            _ ≤ B' (t : ℝ) := hmono
            _ < c1 * ((2 * m : ℕ) : ℝ) ^ (2 * p - 1) * (t : ℝ) := hB't_lt
            _ ≤ M (((2 * m : ℕ) : ℝ) - (t : ℝ)) := hM_lb

/-- **Theorem 2 (`theorem2_global_lower_bound`):** For every `p ∈ (1/2, 1)`, there exist `c > 0`
and `d₀ ≥ 3` such that for all `d ≥ d₀`, there is a single-source equal-mass Gilbert–Steiner
instance whose unique global minimizer is a star of degree `≥ c * d^{1/(2(1-p))}` at `0`. -/
theorem theorem2_global_lower_bound_proof (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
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
  have hp0 : 0 < p := by linarith
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have h2_1mp_pos : 0 < 2 * (1 - p) := by linarith
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * p - 1) := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2p1_pos
  have h2neg_lt1 : (2 : ℝ) ^ (-(2 * (1 - p))) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -(2 * (1 - p)) < 0 by linarith)
  -- Explicit constants matching `scout_arxiv_gilbert_steiner.md` Step 3
  set δ : ℝ := ((2 : ℝ) ^ (2 * p - 1) - 1) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set Cδ : ℝ := 2 + 1 / δ
  have hCδ_pos : 0 < Cδ := by positivity
  set c0 : ℝ := min (2 * δ / (2 : ℝ) ^ (2 * p - 1)) ((1 - (2 : ℝ) ^ (-(2 * (1 - p)))) / 2)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]; exact lt_min (by positivity) (by linarith)
  set c1 : ℝ := 2 * (1 - p) / (2 : ℝ) ^ (2 * p)
  have hc1_pos : 0 < c1 := by positivity
  set Kp : ℝ := 7 / 2 + 1 / (2 * Real.exp 1 * (1 - p))
  have hKp_pos : 0 < Kp := by positivity
  set K' : ℝ := 7 / 2 + 1 / Real.exp 1
  have hK'_pos : 0 < K' := by positivity
  set ctilde : ℝ := min (c0 / (Cδ * Kp)) (c1 / (2 * Cδ * K'))
  have hctilde_pos : 0 < ctilde := by
    dsimp only [ctilde]; exact lt_min (by positivity) (by positivity)
  set cstar : ℝ := (1 / 2 : ℝ) * (ctilde / 2) ^ (1 / (2 * (1 - p)))
  have hcstar_pos : 0 < cstar := by positivity
  -- Threshold `s₁(p)` and `k₀(p)`
  set s1 : ℝ := (2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p))))) ^ (1 / (2 * p - 1))
  have hs1_base_gt2 : 2 < 2 * (1 + δ) / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) := by
    rw [lt_div_iff₀ (by linarith)]
    have h2n_pos : 0 < (2 : ℝ) ^ (-(2 * (1 - p))) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hs1_gt1 : 1 < s1 := by
    dsimp only [s1]
    exact Real.one_lt_rpow (by linarith) (by positivity)
  have hs1_pos : 0 < s1 := by linarith
  -- Choose `k₀ : ℕ` so that all `k ≥ k₀` satisfy the finite-threshold conditions
  set kA : ℝ := max (4 * s1) (s1 * ((2 : ℝ) ^ (2 * p - 1) / δ) ^ (1 / (2 * (1 - p))))
  set kB : ℝ := (2 * (1 + δ) / c1) ^ (1 / (2 * p - 1))
  set k0 : ℕ := max 4 (Nat.ceil (max kA kB) + 1)
  have hk0_ge4 : 4 ≤ k0 := le_max_left _ _
  have hk0_gt : ∀ k : ℕ, k0 ≤ k → kA < (k : ℝ) ∧ kB < (k : ℝ) := fun k hk => by
    have h1 : Nat.ceil (max kA kB) + 1 ≤ k := (le_max_right _ _).trans hk
    have h2 : max kA kB < (k : ℝ) := by
      have hceil : max kA kB ≤ (Nat.ceil (max kA kB) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (max kA kB) : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h2, lt_of_le_of_lt (le_max_right _ _) h2⟩
  -- Choose `d₀ ≥ 3` so that `(ctilde * (d₀ - 1))^{1/(2(1-p))} ≥ k0 + 2`
  set d0 : ℕ := max 3 (Nat.ceil (((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde) + 2)
  have hd0_ge3 : 3 ≤ d0 := le_max_left _ _
  refine ⟨cstar, hcstar_pos, d0, hd0_ge3, fun d hd => ?_⟩
  have hd3 : 3 ≤ d := hd0_ge3.trans hd
  have hd2 : 2 ≤ d := by omega
  set n : ℕ := d - 1
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set R : ℝ := (ctilde * (n : ℝ)) ^ (1 / (2 * (1 - p)))
  have hR_ge : ((k0 + 2 : ℕ) : ℝ) ≤ R := by
    have hd_hi : Nat.ceil (((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde) + 2 ≤ d :=
      (le_max_right _ _).trans hd
    have hn_hi : Nat.ceil (((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde) + 1 ≤ n := by omega
    have hceil : ((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde)
      have h2 : (Nat.ceil (((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) / ctilde) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil _ ≤ n by omega)
      exact h1.trans h2
    have hmul : ((k0 + 2 : ℕ) : ℝ) ^ (2 * (1 - p)) ≤ ctilde * (n : ℝ) := by
      have := (div_le_iff₀ hctilde_pos).mp hceil; linarith
    have hr := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / (2 * (1 - p)))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2_1mp_pos.ne', Real.rpow_one] at hr
    exact hr
  -- Choose `m := ⌈R / 2⌉ - 1` so `k = 2 * m` is the largest even integer strictly `< R`!
  set m : ℕ := Nat.ceil (R / 2) - 1
  have hR_ge6 : (6 : ℝ) ≤ R := by
    have : (6 : ℝ) ≤ ((k0 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ k0 + 2 by omega)
    linarith
  have hm_ge2 : 2 ≤ m := by
    have hR2 : (3 : ℝ) ≤ R / 2 := by linarith
    have hc3 : 3 ≤ Nat.ceil (R / 2) := by exact_mod_cast hR2.trans (Nat.le_ceil _)
    omega
  set k : ℕ := 2 * m
  have hk_lt_R : (k : ℝ) < R := by
    have hpos_c : 1 ≤ Nat.ceil (R / 2) := by omega
    have hlt_half : (m : ℝ) < R / 2 := by
      have hsub : (m : ℝ) = (Nat.ceil (R / 2) : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub hpos_c, Nat.cast_one]
      have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ R / 2 by linarith)
      linarith
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by push_cast [k]; ring
    linarith
  have hR_le_k2 : R ≤ (k : ℝ) + 2 := by
    have hpos_c : 1 ≤ Nat.ceil (R / 2) := by omega
    have hceil := Nat.le_ceil (R / 2)
    have hsub : (m : ℝ) + 1 = (Nat.ceil (R / 2) : ℝ) := by
      dsimp only [m]; rw [Nat.cast_sub hpos_c, Nat.cast_one]; ring
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by push_cast [k]; ring
    linarith
  have hk_ge_k0 : k0 ≤ k := by
    have : (k0 : ℝ) ≤ (k : ℝ) := by
      have hcast : ((k0 + 2 : ℕ) : ℝ) = (k0 : ℝ) + 2 := by push_cast; ring
      linarith
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Key relation: `k^{2(1-p)} < ctilde * n`
  have hk_pow_lt : (k : ℝ) ^ (2 * (1 - p)) < ctilde * (n : ℝ) := by
    have h1 := Real.rpow_lt_rpow hk_pos.le hk_lt_R h2_1mp_pos
    have h2 : R ^ (2 * (1 - p)) = ctilde * (n : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2_1mp_pos.ne', Real.rpow_one]
    linarith
  -- Degree lower bound `cstar * d^{1/(2(1-p))} ≤ 2*m + 1`
  have hdeg_lb : cstar * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    have hd_half : (d : ℝ) / 2 ≤ (n : ℝ) := by
      have hn_eq : (n : ℝ) = (d : ℝ) - 1 := by
        dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hR_lb : (ctilde / 2) ^ (1 / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ R := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg d)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have : ctilde / 2 * (d : ℝ) = ctilde * ((d : ℝ) / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hd_half hctilde_pos.le
    have hk1_ge : R / 2 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast [k]; ring
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      linarith
    dsimp only [cstar]
    linarith
  -- Obtain deterministic Rademacher unit vectors `u₀ : Fin m → Rn n` and embed into `eLast^⊥ ⊂ Rn d`
  obtain ⟨u0, hu0_norm, hu0_good⟩ := exists_good_unit_vectors hn2 hm_ge2
  let u : Fin m → Rn d := fun j => embedEquator d hd2 (u0 j)
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j => by
    dsimp only [u]; rw [embedEquator_norm, hu0_norm j]
  have hu_orth : ∀ j, ⟪u j, eLast d hd2⟫_ℝ = 0 := fun j => embedEquator_orth d hd2 (u0 j)
  -- Define `B'(s) = (1 + δ) * s + Cδ * s * x_s / n` and prove `‖∑_{j ∈ J} σ_j u_j‖^2 < B'(|J|)`
  let xFun : ℝ → ℝ := fun s => s * Real.log (Real.exp 1 * (k : ℝ) / s) + s + 3
  let B' : ℝ → ℝ := fun s => (1 + δ) * s + Cδ * (s * xFun s) / (n : ℝ)
  have hB'_bound : ∀ (J : Finset (Fin m)), 2 ≤ J.card → ∀ (σ : Fin m → ℝ), (∀ j, |σ j| = 1) →
      ‖∑ j ∈ J, σ j • u j‖ ^ 2 < B' (J.card : ℝ) := by
    intro J hJ σ hσ
    have hnorm_eq : ‖∑ j ∈ J, σ j • u j‖ ^ 2 = ‖∑ j ∈ J, σ j • u0 j‖ ^ 2 := by
      dsimp only [u]; rw [embedEquator_sum_smul, embedEquator_norm]
    rw [hnorm_eq]
    have hgood := hu0_good J hJ σ hσ
    dsimp only at hgood
    have hk_eq : 2 * (m : ℝ) = (k : ℝ) := by push_cast [k]; ring
    rw [hk_eq] at hgood
    set s : ℝ := (J.card : ℝ)
    have hs_pos : 0 < s := by positivity
    have hxs_nn : 0 ≤ xFun s := by
      dsimp only [xFun]
      have hsm : s ≤ (m : ℝ) := by
        dsimp only [s]
        exact_mod_cast (show J.card ≤ m by simpa [Fintype.card_fin] using Finset.card_le_univ J)
      have hrat : 1 ≤ Real.exp 1 * (k : ℝ) / s := by
        rw [one_le_div hs_pos]
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        have hsk : s ≤ (k : ℝ) := by linarith
        calc s ≤ 1 * (k : ℝ) := by linarith
          _ ≤ Real.exp 1 * (k : ℝ) := mul_le_mul_of_nonneg_right he1 hk_pos.le
      have hlog_nn := Real.log_nonneg hrat
      have hmul_nn := mul_nonneg hs_pos.le hlog_nn
      linarith
    have hamgm := two_mul_sqrt_le hδ_pos (div_nonneg hxs_nn hn_pos.le)
    have hle_B' : s * (1 + 2 * Real.sqrt (xFun s / (n : ℝ)) + 2 * xFun s / (n : ℝ)) ≤ B' s := by
      dsimp only [B', Cδ]
      have h1 : 1 + 2 * Real.sqrt (xFun s / (n : ℝ)) + 2 * xFun s / (n : ℝ) ≤
          (1 + δ) + (2 + 1 / δ) * (xFun s / (n : ℝ)) := by
        have hlin : (2 + 1 / δ) * (xFun s / (n : ℝ)) =
            2 * xFun s / (n : ℝ) + xFun s / (n : ℝ) / δ := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
      calc s * (1 + 2 * Real.sqrt (xFun s / (n : ℝ)) + 2 * xFun s / (n : ℝ))
          ≤ s * ((1 + δ) + (2 + 1 / δ) * (xFun s / (n : ℝ))) := h2
        _ = (1 + δ) * s + (2 + 1 / δ) * (s * xFun s) / (n : ℝ) := by ring
    exact lt_of_lt_of_le hgood hle_B'
  -- Monotonicity of `B'` on `[1, k]`
  have hB'_mono : MonotoneOn B' (Set.Icc 1 (k : ℝ)) := by
    intro a ha b hb hab
    dsimp only [B']
    have h1 : (1 + δ) * a ≤ (1 + δ) * b := mul_le_mul_of_nonneg_left hab (by linarith)
    have h2 : a * xFun a ≤ b * xFun b := mono_s_xs (by exact_mod_cast (show 2 ≤ k by omega)) ha hb hab
    have h3 : Cδ * (a * xFun a) / (n : ℝ) ≤ Cδ * (b * xFun b) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCδ_pos.le) hn_pos.le
    linarith
  -- Key threshold properties for `k ≥ k0`
  have ⟨hkA_lt, hkB_lt⟩ := hk0_gt k hk_ge_k0
  have hs1_ratio : (s1 / (k : ℝ)) ^ (2 * (1 - p)) ≤ δ / (2 : ℝ) ^ (2 * p - 1) := by
    have h1 : s1 * ((2 : ℝ) ^ (2 * p - 1) / δ) ^ (1 / (2 * (1 - p))) < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hkA_lt
    have h2 : ((2 : ℝ) ^ (2 * p - 1) / δ) ^ (1 / (2 * (1 - p))) ≤ (k : ℝ) / s1 := by
      rw [le_div_iff₀ hs1_pos]; linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 h2_1mp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2_1mp_pos.ne', Real.rpow_one,
      Real.div_rpow hk_pos.le hs1_pos.le] at h3
    have h4 := inv_anti₀ (by positivity : 0 < (2 : ℝ) ^ (2 * p - 1) / δ) h3
    rw [inv_div, inv_div, ← Real.div_rpow hs1_pos.le hk_pos.le] at h4
    exact h4
  have hc1_gt : 2 * (1 + δ) < c1 * (k : ℝ) ^ (2 * p - 1) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hkB_lt h2p1_pos
    dsimp only [kB] at h1
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2p1_pos.ne', Real.rpow_one] at h1
    exact (div_lt_iff₀ hc1_pos).mp h1 |> fun h => by linarith
  -- Apply extracted Case 1 / Case 2 bounds + calibration verification
  have hck_sq : (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2 = ((2 * m : ℕ) : ℝ) ^ (-(2 * (1 - p))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    congr 1; push_cast; ring
  have ⟨hCase1_B'_raw, hCase1_one_raw⟩ :=
    t2_case1_bounds hp1 hp2 hn_pos hk_pos rfl hCδ_pos (min_le_left _ _) (min_le_right _ _)
      rfl (min_le_left _ _) rfl hs1_ratio hk_pow_lt
  have ⟨hCase2_M_raw, hCase2_B'_raw⟩ :=
    t2_case2_bounds hp1 hp2 hn_pos hk_pos hCδ_pos rfl rfl (min_le_right _ _) hc1_gt hk_pow_lt
  have ⟨hinj, hS⟩ := t2_verify_calibration hd2 hm_ge2 hp1 hp2 hu_norm hu_orth hB'_bound hB'_mono
    hc1_pos (by linarith)
    (fun s h1 h2 => by rw [hck_sq]; exact hCase1_B'_raw s h1 h2)
    (fun s h1 h2 => by rw [hck_sq]; exact hCase1_one_raw s h1 h2)
    (fun t h1 h2 => by rw [hck_sq]; exact hCase2_M_raw t h1 h2)
    hCase2_B'_raw
  -- Apply Lemma 3(2) (`calibration_star_unique_minimizer`) & lift to `maxBranchingDeg`!
  have hm1 : 1 ≤ m := by omega
  have hcal := calibration_star_unique_minimizer hd2 hm1 hp0 hp2 hu_norm hu_orth hinj hS
  let μ := starBalance hd2 p u
  let Tstar := starNetwork hd2 hm1 hp2 hu_norm hu_orth hinj
  have hSS := starBalance_isSingleSource hd2 hm1 p u
  have hBr := starNetwork_isBranchingPoint hd2 hm1 hp2 hu_norm hu_orth hinj
  have hEq := starNetwork_hasEqualOutMasses hd2 hm1 hp2 hu_norm hu_orth hinj
  have hTdeg : Tstar.deg 0 = 2 * m + 1 := starNetwork_deg hd2 hm1 hp2 hu_norm hu_orth hinj
  have hle := star_le_maxDegrees hd2 hp1 hp2 hSS hcal.1 hBr hEq
  refine ⟨μ, Tstar, hSS, hcal.1, hBr, hEq, ?_, ?_, ?_, ?_⟩
  · rw [hTdeg]; exact hdeg_lb
  · intro G hGadm hGle
    have h := hcal.2 G hGadm hGle
    exact ⟨h.1, h.2.1.trans hTdeg.symm, h.2.2⟩
  · exact hdeg_lb.trans (by exact_mod_cast (hTdeg ▸ hle.1))
  · exact hdeg_lb.trans (by exact_mod_cast (hTdeg ▸ hle.2))

/-! ### 4. Proposition 4a: Explicit Deterministic Cross-Polytope Star (Eq. (6)) -/

/-- Exact coercion equality between `((min s (min (2*d - 2 - s) (d - 1)) : ℕ) : ℝ)` and the
real-valued expression `(min s (min (2*d - 2 - s) (d - 1)) : ℝ)` used in `Challenge.lean`. -/
private lemma prop4_min_cast {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ 2 * d - 2) :
    ((min s (min (2 * d - 2 - s) (d - 1)) : ℕ) : ℝ) =
      (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) := by
  have h1 : ((2 * d - 2 - s : ℕ) : ℝ) = 2 * (d : ℝ) - 2 - (s : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_sub (by omega : 2 ≤ 2 * d)]
    push_cast; ring
  have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [Nat.cast_min, Nat.cast_min, h1, h2]

/-- **Proposition 4a (`proposition4_cross_polytope_star`):** For every `d ≥ 4` and `p ∈ (1/2, 1)`
satisfying Eq. (6), the cross-polytope star of degree `2d - 1` is the unique global minimizer. -/
theorem proposition4_cross_polytope_star_proof (d : ℕ) (hd : 4 ≤ d) (p : ℝ)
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
  have hd2 : 2 ≤ d := by omega
  have hp0 : 0 < p := by linarith
  set m : ℕ := d - 1
  have hm1 : 1 ≤ m := by omega
  have h2m_eq : 2 * m = 2 * d - 2 := by omega
  have h2m1_eq : 2 * m + 1 = 2 * d - 1 := by omega
  let u : Fin m → Rn d := fun j => basisVec (⟨j.1, by omega⟩ : Fin d)
  have hu_norm : ∀ j : Fin m, ‖u j‖ = 1 := fun j => norm_basisVec ⟨j.1, by omega⟩
  have hu_orth : ∀ j : Fin m, ⟪u j, eLast d hd2⟫_ℝ = 0 := fun j =>
    inner_basisVec_ne (fun h => by have := congrArg (Fin.val : Fin d → ℕ) h; dsimp at this; omega)
  have hu_pair_orth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ⟪u j₁, u j₂⟫_ℝ = 0 := fun j₁ j₂ hne =>
    inner_basisVec_ne (fun h => hne (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)))
  -- Injectivity of `starVec hd2 p u`
  have hinj : Function.Injective (starVec hd2 p u) := by
    intro i j hij
    have hck0 : 0 < ((2 * m : ℕ) : ℝ) ^ (p - 1) := ck_pos hm1 p
    have hck1 : ((2 * m : ℕ) : ℝ) ^ (p - 1) < 1 := ck_lt_one hm1 hp2
    have hsk_pos : 0 < Real.sqrt (1 - (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hdiff : starVec hd2 p u i - starVec hd2 p u j =
        Real.sqrt (1 - (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2) • (uFull u i - uFull u j) := by
      unfold starVec; dsimp only; rw [smul_sub]; abel
    rw [hij, sub_self] at hdiff
    have hueq : uFull u i = uFull u j :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff.symm).resolve_left hsk_pos.ne')
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · unfold uFull at hueq; simp only [hi, hj, dite_true] at hueq
      have hcoord := congrArg (fun x : Rn d => x.ofLp ⟨i.1, by omega⟩) hueq
      simp only [u, basisVec, WithLp.ofLp_toLp, ite_true] at hcoord
      by_contra hne
      have hne' : (⟨i.1, by omega⟩ : Fin d) ≠ ⟨j.1, by omega⟩ := fun h =>
        hne (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      rw [if_neg hne'] at hcoord; norm_num at hcoord
    · unfold uFull at hueq; simp only [hi, hj, dite_true, dite_false] at hueq
      have hcoord := congrArg (fun x : Rn d => x.ofLp ⟨i.1, by omega⟩) hueq
      simp only [u, basisVec, PiLp.neg_apply, WithLp.ofLp_toLp, ite_true] at hcoord
      split_ifs at hcoord <;> norm_num at hcoord
    · unfold uFull at hueq; simp only [hi, hj, dite_true, dite_false] at hueq
      have hcoord := congrArg (fun x : Rn d => x.ofLp ⟨j.1, by omega⟩) hueq
      simp only [u, basisVec, PiLp.neg_apply, WithLp.ofLp_toLp, ite_true] at hcoord
      split_ifs at hcoord <;> norm_num at hcoord
    · unfold uFull at hueq; simp only [hi, hj, dite_false] at hueq
      have hcoord := congrArg (fun x : Rn d => x.ofLp ⟨i.1 - m, by omega⟩) hueq
      simp only [u, basisVec, PiLp.neg_apply, WithLp.ofLp_toLp, ite_true] at hcoord
      by_contra hne
      have hne' : (⟨i.1 - m, by omega⟩ : Fin d) ≠ ⟨j.1 - m, by omega⟩ := fun h => by
        have := congrArg (Fin.val : Fin d → ℕ) h; dsimp at this; apply hne; exact Fin.ext (by omega)
      rw [if_neg hne'] at hcoord; norm_num at hcoord
  -- Verify `(S)` from `hcond` via `antipodal_cancel` + coordinate orthogonality!
  have hS : ∀ A : Finset (Fin (2 * m)), 2 ≤ A.card → A.card ≤ 2 * m - 1 →
      ‖∑ i ∈ A, starVec hd2 p u i‖ < (A.card : ℝ) ^ p := by
    intro A hA2 hAk1
    set s : ℕ := A.card
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    suffices hsq : ‖∑ i ∈ A, starVec hd2 p u i‖ ^ 2 < ((s : ℝ) ^ p) ^ 2 by
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hs_pos.le p)] at hsqrt
    rw [norm_sq_sum_starVec hd2 hm1 hp2 hu_orth A, ← Real.rpow_natCast ((s : ℝ) ^ p) 2,
      ← Real.rpow_mul hs_pos.le, show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
    obtain ⟨J, σ, hσ, hvec, hJleA, hJleC, hJlem, _⟩ := antipodal_cancel u A
    have hnorm_J : ‖∑ i ∈ A, uFull u i‖ ^ 2 = (J.card : ℝ) := by
      rw [hvec, ← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ j ∈ J, ⟪σ j • u j, ∑ j' ∈ J, σ j' • u j'⟫_ℝ = 1 := fun j hj => by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            hu_norm j, one_pow, mul_one, ← sq, ← sq_abs, hσ j, one_pow]
        · intro j' _ hne
          rw [real_inner_smul_left, real_inner_smul_right, hu_pair_orth j j' hne.symm,
            mul_zero, mul_zero]
        · intro h; exact absurd hj h
      rw [Finset.sum_congr rfl hterm]; simp
    have hJle_min : (J.card : ℝ) ≤ (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) := by
      rw [← prop4_min_cast (by omega : 1 ≤ d) (by omega : s ≤ 2 * d - 2)]
      exact_mod_cast (show J.card ≤ min s (min (2 * d - 2 - s) (d - 1)) by omega)
    have hck_sq : (((2 * m : ℕ) : ℝ) ^ (p - 1)) ^ 2 = ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1)) := by
      rw [h2m_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have h1m_nn : 0 ≤ 1 - ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1)) := by
      have hlt : ((2 * m : ℕ) : ℝ) ^ (p - 1) < 1 := ck_lt_one hm1 hp2
      have hpos : 0 < ((2 * m : ℕ) : ℝ) ^ (p - 1) := ck_pos hm1 p
      rw [← hck_sq]; nlinarith
    have hc := hcond s hA2 (by omega)
    rw [hck_sq, hnorm_J]
    have hle := mul_le_mul_of_nonneg_left hJle_min h1m_nn
    linarith
  have hcal := calibration_star_unique_minimizer hd2 hm1 hp0 hp2 hu_norm hu_orth hinj hS
  let μ := starBalance hd2 p u
  let Tstar := starNetwork hd2 hm1 hp2 hu_norm hu_orth hinj
  have hSS := starBalance_isSingleSource hd2 hm1 p u
  have hBr := starNetwork_isBranchingPoint hd2 hm1 hp2 hu_norm hu_orth hinj
  have hEq := starNetwork_hasEqualOutMasses hd2 hm1 hp2 hu_norm hu_orth hinj
  have hTdeg : Tstar.deg 0 = 2 * d - 1 := by
    rw [starNetwork_deg hd2 hm1 hp2 hu_norm hu_orth hinj, h2m1_eq]
  have ⟨hle_eq, hle_all⟩ := star_le_maxDegrees hd2 hp1 hp2 hSS hcal.1 hBr hEq
  refine ⟨μ, Tstar, hSS, hcal.1, hBr, hEq, hTdeg, ?_, hTdeg ▸ hle_eq, hTdeg ▸ hle_all⟩
  intro G hGadm hGle
  have h := hcal.2 G hGadm hGle
  exact ⟨h.1, h.2.1.trans h2m1_eq, h.2.2⟩

/-! ### 5. Proposition 4b: Thresholds (`p → 1⁻` for Fixed `d ≥ 4`, and `d → ∞` for Fixed `p`) -/

/-- `k^2 < 2^k` for all `k ≥ 5`. -/
private lemma sq_lt_two_pow {k : ℕ} (hk : 5 ≤ k) : k ^ 2 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 4
    · subst hn; norm_num
    · have hn5 : 5 ≤ n := by omega
      have hih := ih hn5
      have hlin : 2 * n + 1 < n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ < n ^ 2 + n ^ 2 := by omega
        _ < 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- `Real.log k < k / 3` for all `k ≥ 6`. -/
private lemma log_lt_div_three {k : ℝ} (hk : 6 ≤ k) : Real.log k < k / 3 := by
  set x : ℝ := k / 3
  have hx2 : 2 ≤ x := by dsimp only [x]; linarith
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_one, zero_add] at hexp
  have hpoly : 3 * x < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hfactor : x ^ 3 + 3 * x ^ 2 - 12 * x + 6 = (x - 2) * (x ^ 2 + 5 * x - 2) + 2 := by ring
    have hpos1 : 0 ≤ x - 2 := by linarith
    have hpos2 : 0 ≤ x ^ 2 + 5 * x - 2 := by nlinarith
    have hpos3 : 0 < x ^ 3 + 3 * x ^ 2 - 12 * x + 6 := by nlinarith
    linarith
  have hk_lt : k < Real.exp x := by
    have : 3 * x = k := by dsimp only [x]; ring
    linarith
  have := Real.log_lt_log (by linarith) hk_lt
  rwa [Real.log_exp] at this

/-- `2 * y < Real.log ((1 + y) / (1 - y))` for `0 < y < 1`. -/
private lemma two_mul_lt_log_ratio {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    2 * y < Real.log ((1 + y) / (1 - y)) := by
  let φ : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (2 * t ^ 2 / ((1 + t) * (1 - t))) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have d1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have hl := ha.log h1.ne'
      convert hl using 1; ring
    have d2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hl := ha.log h2.ne'
      convert hl using 1; ring
    have d3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t :=
        (hasDerivAt_id t).const_mul (2 : ℝ)
      rwa [mul_one] at ha
    convert (d1.sub d2).sub d3 using 1
    field_simp [h1.ne', h2.ne']; ring
  have hcont : ContinuousOn φ (Set.Icc 0 y) := by
    refine (ContinuousOn.sub ?_ ?_).sub (continuousOn_const.mul continuousOn_id)
    · exact (continuousOn_const.add continuousOn_id).log fun t ht =>
        (show 0 < 1 + t by linarith [ht.1]).ne'
    · exact (continuousOn_const.sub continuousOn_id).log fun t ht =>
        (show 0 < 1 - t by linarith [ht.2, hy1]).ne'
  have hstrict : StrictMonoOn φ (Set.Icc 0 y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 y) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hy1⟩
    rw [(hderiv t ht01).deriv]
    have ht0 : 0 < t := ht.1
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht01.2]
    positivity
  have hgt := hstrict (Set.left_mem_Icc.mpr hy0.le) (Set.right_mem_Icc.mpr hy0.le) hy0
  simp only [φ, add_zero, sub_zero, Real.log_one, mul_zero] at hgt
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

/-- Key derivative-sign inequality for Proposition 4b (Part 1):
for `k ≥ 6` and `s ∈ {2..k-1}`, `min(s, k - s) * log k < s^2 * log(k / s)`. -/
private lemma prop4_deriv_neg_ineq {k s : ℕ} (hk : 6 ≤ k) (hs2 : 2 ≤ s) (hsk : s ≤ k - 1) :
    ((min s (k - s) : ℕ) : ℝ) * Real.log (k : ℝ) <
      (s : ℝ) ^ 2 * Real.log ((k : ℝ) / (s : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  by_cases hhalf : 2 * s ≤ k
  · -- `2 ≤ s ≤ k / 2`: reduce to `(s - 1) * log k - s * log s > 0`
    have hmin : min s (k - s) = s := min_eq_left (by omega)
    rw [hmin, Real.log_div hk_pos.ne' hs_pos.ne']
    suffices hg : 0 < ((s : ℝ) - 1) * Real.log (k : ℝ) - (s : ℝ) * Real.log (s : ℝ) by nlinarith
    -- Study `g(t) = (t - 1) * log k - t * log t` on `[2, k / 2]`: increasing on `[2, k/e]`, decreasing on `[k/e, k/2]`
    let g : ℝ → ℝ := fun t => (t - 1) * Real.log (k : ℝ) - t * Real.log t
    have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (Real.log (k : ℝ) - Real.log t - 1) t := by
      intro t ht
      have d1 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (k : ℝ)) (Real.log (k : ℝ)) t := by
        have hsub : HasDerivAt (fun x : ℝ => x - 1) (1 - 0) t :=
          (hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))
        have hm := hsub.mul_const (Real.log (k : ℝ))
        convert hm using 1; ring
      have d2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
        have hprod : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
        convert hprod using 1; field_simp [ht.ne']
      convert d1.sub d2 using 1; ring
    have hg_cont : ContinuousOn g (Set.Ici 1) := by
      refine ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).sub ?_
      exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht =>
        (show 0 < t by linarith [show (1 : ℝ) ≤ t from ht]).ne')
    have hg2 : 0 < g 2 := by
      dsimp only [g]
      have hk4 : (4 : ℝ) < (k : ℝ) := by exact_mod_cast (show 4 < k by omega)
      have hlog4 : Real.log 4 < Real.log (k : ℝ) := Real.log_lt_log (by norm_num) hk4
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have hgk2 : 0 < g ((k : ℝ) / 2) := by
      dsimp only [g]
      have h2pow : (k : ℝ) ^ 2 < (2 : ℝ) ^ k := by exact_mod_cast sq_lt_two_pow (by omega)
      have hlog_ineq : 2 * Real.log (k : ℝ) < (k : ℝ) * Real.log 2 := by
        have h := Real.log_lt_log (by positivity) h2pow
        rw [Real.log_pow, Real.log_pow] at h; simpa using h
      rw [Real.log_div hk_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    set t0 : ℝ := (k : ℝ) / Real.exp 1
    have ht0_pos : 0 < t0 := div_pos hk_pos (Real.exp_pos 1)
    have hlog_t0 : Real.log t0 = Real.log (k : ℝ) - 1 := by
      dsimp only [t0]; rw [Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have hsk2R : (s : ℝ) ≤ (k : ℝ) / 2 := by
      have : 2 * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhalf
      linarith
    by_cases hst0 : (s : ℝ) ≤ t0
    · -- `g` is monotone on `[2, s]` since `t ≤ t0 => log t ≤ log k - 1`
      have hmono : MonotoneOn g (Set.Icc 2 (s : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 2 (s : ℝ))
          (hg_cont.mono fun t ht => by show (1 : ℝ) ≤ t; linarith [ht.1])
          (fun t ht => (hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [(hg_deriv t ht_pos).deriv]
        have := Real.log_le_log ht_pos (le_trans ht.2.le hst0)
        linarith
      have := hmono (Set.left_mem_Icc.mpr hs2R) (Set.right_mem_Icc.mpr hs2R) hs2R
      exact lt_of_lt_of_le hg2 this
    · push Not at hst0
      -- `g` is antitone on `[s, k / 2]` since `t ≥ s > t0 => log t ≥ log k - 1`
      have hanti : AntitoneOn g (Set.Icc (s : ℝ) ((k : ℝ) / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (s : ℝ) ((k : ℝ) / 2))
          (hg_cont.mono fun t ht => by show (1 : ℝ) ≤ t; linarith [ht.1])
          (fun t ht => (hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [(hg_deriv t ht_pos).deriv]
        have := Real.log_le_log ht0_pos (le_trans hst0.le ht.1.le)
        linarith
      have := hanti (Set.left_mem_Icc.mpr hsk2R) (Set.right_mem_Icc.mpr hsk2R) hsk2R
      exact lt_of_lt_of_le hgk2 this
  · -- `k / 2 < s ≤ k - 1`: use `log(k/s) > 2(k-s)/(k+s)` and `2 s^2 / (k + s) > k / 3 > log k`
    have hmin : min s (k - s) = k - s := min_eq_right (by omega)
    rw [hmin]
    have hks_pos : (0 : ℝ) < ((k - s : ℕ) : ℝ) := by
      have : 1 ≤ k - s := by omega
      exact_mod_cast this
    have hks_cast : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub (by omega : s ≤ k)]
    set y : ℝ := ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (s : ℝ))
    have hy0 : 0 < y := by dsimp only [y]; rw [← hks_cast]; positivity
    have hy1 : y < 1 := by
      dsimp only [y]; rw [div_lt_one (by positivity)]; linarith
    have hrat_eq : (1 + y) / (1 - y) = (k : ℝ) / (s : ℝ) := by
      dsimp only [y]; field_simp [(show (k : ℝ) + (s : ℝ) ≠ 0 by positivity), hs_pos.ne']; ring
    have hlog_gt : 2 * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (s : ℝ)) < Real.log ((k : ℝ) / (s : ℝ)) := by
      have := two_mul_lt_log_ratio hy0 hy1
      rw [hrat_eq] at this
      dsimp only [y] at this
      rwa [← mul_div_assoc] at this
    have hs_gt : (k : ℝ) / 2 < (s : ℝ) := by
      have : k < 2 * s := by omega
      have : (k : ℝ) < 2 * (s : ℝ) := by exact_mod_cast this
      linarith
    have hquad : (k : ℝ) / 3 * ((k : ℝ) + (s : ℝ)) < 2 * (s : ℝ) ^ 2 := by nlinarith
    have hlogk_lt : Real.log (k : ℝ) < (k : ℝ) / 3 := log_lt_div_three (by exact_mod_cast hk)
    have hstep1 : Real.log (k : ℝ) * ((k : ℝ) + (s : ℝ)) < 2 * (s : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right hlogk_lt (show 0 < (k : ℝ) + (s : ℝ) by positivity)
      linarith
    have hstep2 : ((k : ℝ) - (s : ℝ)) * Real.log (k : ℝ) <
        (s : ℝ) ^ 2 * (2 * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (s : ℝ))) := by
      rw [show (s : ℝ) ^ 2 * (2 * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (s : ℝ))) =
        ((k : ℝ) - (s : ℝ)) * (2 * (s : ℝ) ^ 2) / ((k : ℝ) + (s : ℝ)) by ring,
        lt_div_iff₀ (show 0 < (k : ℝ) + (s : ℝ) by positivity)]
      have hpos_ks : 0 < (k : ℝ) - (s : ℝ) := hks_cast ▸ hks_pos
      nlinarith
    have hstep3 : (s : ℝ) ^ 2 * (2 * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (s : ℝ))) <
        (s : ℝ) ^ 2 * Real.log ((k : ℝ) / (s : ℝ)) :=
      mul_lt_mul_of_pos_left hlog_gt (sq_pos_of_pos hs_pos)
    rw [hks_cast]; linarith

/-- **Proposition 4b (`proposition4_thresholds`):**
1. For every fixed `d ≥ 4`, Eq. (6) holds for all `p` sufficiently close to `1⁻`.
2. For every fixed `p ∈ (1/2, 1)`, Eq. (6) holds for all sufficiently large `d`. -/
theorem proposition4_thresholds_proof :
    (∀ d : ℕ, 4 ≤ d → ∃ p₀ : ℝ, 1 / 2 < p₀ ∧ p₀ < 1 ∧
      ∀ p : ℝ, p₀ < p → p < 1 →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) ∧
    (∀ p : ℝ, 1 / 2 < p → p < 1 → ∃ d₁ : ℕ, 4 ≤ d₁ ∧
      ∀ d : ℕ, d₁ ≤ d →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) := by
  constructor
  · -- Part 1: fixed `d ≥ 4`, `p → 1⁻`
    intro d hd
    set k : ℕ := 2 * d - 2
    have hk6 : 6 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    -- For each `s ∈ Icc 2 (2 * d - 3)`, find `δ_s > 0` such that `f_s(p) > 0` for `p ∈ (1 - δ_s, 1)`
    have hex_each : ∀ s : ℕ, 2 ≤ s → s ≤ 2 * d - 3 →
        ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 1 - δ < p → p < 1 →
          (s : ℝ) ^ 2 * (k : ℝ) ^ (2 * (p - 1)) +
            (1 - (k : ℝ) ^ (2 * (p - 1))) *
              (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) < (s : ℝ) ^ (2 * p) := by
      intro s hs2 hsk
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      set M : ℝ := (min s (min (2 * d - 2 - s) (d - 1)) : ℝ)
      let f : ℝ → ℝ := fun p =>
        (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * (k : ℝ) ^ (2 * (p - 1)) -
          (1 - (k : ℝ) ^ (2 * (p - 1))) * M
      have hf1 : f 1 = 0 := by
        dsimp only [f]
        simp only [mul_one, sub_self, mul_zero, Real.rpow_zero, sub_self, zero_mul, sub_zero]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sub_self]
      set D : ℝ := 2 * (s : ℝ) ^ 2 * Real.log (s : ℝ) - 2 * (s : ℝ) ^ 2 * Real.log (k : ℝ) +
        2 * M * Real.log (k : ℝ)
      have hderiv : HasDerivAt f D 1 := by
        have d1 : HasDerivAt (fun p : ℝ => (s : ℝ) ^ (2 * p))
            (2 * (s : ℝ) ^ 2 * Real.log (s : ℝ)) 1 := by
          have ha : HasDerivAt (fun p : ℝ => 2 * p) 2 1 := by
            have h1 : HasDerivAt (fun p : ℝ => 2 * p) (2 * 1) 1 :=
              (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
            rwa [mul_one] at h1
          have hr := (hasDerivAt_const (1 : ℝ) (s : ℝ)).rpow ha hs_pos
          convert hr using 1
          rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        have d2 : HasDerivAt (fun p : ℝ => (k : ℝ) ^ (2 * (p - 1)))
            (2 * Real.log (k : ℝ)) 1 := by
          have ha : HasDerivAt (fun p : ℝ => 2 * (p - 1)) 2 1 := by
            have hsub : HasDerivAt (fun p : ℝ => p - 1) (1 - 0) 1 :=
              (hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))
            have hm := hsub.const_mul (2 : ℝ)
            convert hm using 1; ring
          have hr := (hasDerivAt_const (1 : ℝ) (k : ℝ)).rpow ha hk_pos
          convert hr using 1
          simp only [sub_self, mul_zero, Real.rpow_zero]; ring
        have d3 := d2.const_mul ((s : ℝ) ^ 2)
        have d4 := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub d2).mul_const M
        convert (d1.sub d3).sub d4 using 1
        dsimp only [D]; ring
      have hD_neg : D < 0 := by
        have hM_le : M ≤ ((min s (k - s) : ℕ) : ℝ) := by
          dsimp only [M]
          rw [← prop4_min_cast (by omega : 1 ≤ d) (by omega : s ≤ 2 * d - 2)]
          exact_mod_cast (show min s (min (2 * d - 2 - s) (d - 1)) ≤ min s (k - s) by omega)
        have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
        have hineq := prop4_deriv_neg_ineq hk6 hs2 (by omega)
        rw [Real.log_div hk_pos.ne' hs_pos.ne'] at hineq
        dsimp only [D]
        have hmul := mul_le_mul_of_nonneg_right hM_le hlogk_pos.le
        linarith
      -- `HasDerivAt f D 1` with `D < 0` and `f 1 = 0` yields `δ > 0` with `f p > 0` on `(1 - δ, 1)`
      have hsl : Filter.Tendsto (slope f 1) (nhdsWithin 1 ({1}ᶜ)) (nhds D) :=
        hasDerivAt_iff_tendsto_slope.mp hderiv
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl (-D) (by linarith)
      refine ⟨δ, hδ_pos, fun p hp_lo hp_hi => ?_⟩
      have hdist : dist p 1 < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      have hne : p ∈ ({1}ᶜ : Set ℝ) := by simp [hp_hi.ne]
      have hclose := hδ_prop hne hdist
      rw [Real.dist_eq, slope_def_field, hf1, sub_zero] at hclose
      have hneg : f p / (p - 1) < 0 := by
        have := (abs_lt.mp hclose).2
        linarith
      have hfp_pos : 0 < f p := by
        by_contra hle; push Not at hle
        have hnn : 0 ≤ f p / (p - 1) := div_nonneg_of_nonpos hle (by linarith)
        linarith
      dsimp only [f] at hfp_pos; linarith
    -- Take minimum `δ` over the finite nonempty set `Finset.Icc 2 (2 * d - 3)`
    let Sset : Finset ℕ := Finset.Icc 2 (2 * d - 3)
    have hex_fin : ∀ s ∈ Sset, ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 1 - δ < p → p < 1 →
        (s : ℝ) ^ 2 * (k : ℝ) ^ (2 * (p - 1)) +
          (1 - (k : ℝ) ^ (2 * (p - 1))) *
            (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) < (s : ℝ) ^ (2 * p) :=
      fun s hs => hex_each s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
    choose δFun hδFun_pos hδFun_prop using fun s : Sset => hex_fin s.1 s.2
    classical
    let δmin : ℝ := min (1 / 4) (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩) δFun)
    have hδmin_pos : 0 < δmin := by
      refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      exact fun s _ => hδFun_pos s
    have hδmin_le4 : δmin ≤ 1 / 4 := min_le_left _ _
    refine ⟨1 - δmin, by linarith, by linarith, fun p hp_lo hp_hi => ?_⟩
    have hp1 : 1 / 2 < p := by linarith
    have hcond : ∀ s : ℕ, 2 ≤ s → s ≤ 2 * d - 3 →
        (s : ℝ) ^ 2 * ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1)) +
          (1 - ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1))) *
            (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) < (s : ℝ) ^ (2 * p) := by
      intro s hs2 hsk
      let st : Sset := ⟨s, Finset.mem_Icc.mpr ⟨hs2, hsk⟩⟩
      have hle_s : δmin ≤ δFun st :=
        (min_le_right _ _).trans (Finset.inf'_le δFun (Finset.mem_univ st))
      exact hδFun_prop st p (by linarith) hp_hi
    have hprop := proposition4_cross_polytope_star_proof d hd p hp1 hp_hi hcond
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2⟩ := hprop
    exact ⟨h1, h2⟩
  · -- Part 2: fixed `p ∈ (1/2, 1)`, large `d`
    intro p hp1 hp2
    have h2p1_pos : 0 < 2 * p - 1 := by linarith
    have h2_1mp_pos : 0 < 2 * (1 - p) := by linarith
    have h2_1mp_lt1 : 2 * (1 - p) < 1 := by linarith
    have h2neg_lt1 : (2 : ℝ) ^ (-(2 * (1 - p))) < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show -(2 * (1 - p)) < 0 by linarith)
    have h2m_lt1 : (2 : ℝ) ^ (1 - 2 * p) < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show 1 - 2 * p < 0 by linarith)
    set s1 : ℝ := (2 / (1 - (2 : ℝ) ^ (-(2 * (1 - p))))) ^ (1 / (2 * p - 1))
    have hs1_pos : 0 < s1 := by
      dsimp only [s1]; exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith)) _
    set c1 : ℝ := 2 * (1 - p) / (2 : ℝ) ^ (2 * p)
    have hc1_pos : 0 < c1 := by positivity
    set kA : ℝ := max (2 * s1) (s1 / (1 - (2 : ℝ) ^ (1 - 2 * p)) ^ (1 / (2 * (1 - p))))
    set kB : ℝ := (1 / c1) ^ (1 / (2 * p - 1))
    set d1 : ℕ := max 4 (Nat.ceil (max kA kB) + 2)
    refine ⟨d1, le_max_left _ _, fun d hd => ?_⟩
    have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
    set k : ℕ := 2 * d - 2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk_gt : kA < (k : ℝ) ∧ kB < (k : ℝ) := by
      have hd_hi : Nat.ceil (max kA kB) + 2 ≤ d := (le_max_right _ _).trans hd
      have hk_hi : Nat.ceil (max kA kB) + 1 ≤ k := by omega
      have hceil : max kA kB ≤ (Nat.ceil (max kA kB) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (max kA kB) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_hi
      exact ⟨lt_of_le_of_lt (le_max_left _ _) (by linarith),
        lt_of_le_of_lt (le_max_right _ _) (by linarith)⟩
    have hcond : ∀ s : ℕ, 2 ≤ s → s ≤ 2 * d - 3 →
        (s : ℝ) ^ 2 * ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1)) +
          (1 - ((2 * d - 2 : ℕ) : ℝ) ^ (2 * (p - 1))) *
            (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) < (s : ℝ) ^ (2 * p) := by
      intro s hs2 hsk
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hk_lt1 : (k : ℝ) ^ (2 * (p - 1)) < 1 := by
        have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
        exact Real.rpow_lt_one_of_one_lt_of_neg hk1 (by linarith)
      have h1m_lt1 : 1 - (k : ℝ) ^ (2 * (p - 1)) < 1 := by
        have : 0 < (k : ℝ) ^ (2 * (p - 1)) := Real.rpow_pos_of_pos hk_pos _
        linarith
      -- It suffices to prove `min(s, k - s) < s^{2p} * (1 - (s/k)^{2(1-p)})`
      suffices hmain : ((min s (k - s) : ℕ) : ℝ) <
          (s : ℝ) ^ (2 * p) * (1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p))) by
        have hM_eq : (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) =
            ((min s (min (2 * d - 2 - s) (d - 1)) : ℕ) : ℝ) :=
          (prop4_min_cast (by omega : 1 ≤ d) (by omega : s ≤ 2 * d - 2)).symm
        have hM_le : (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) ≤ ((min s (k - s) : ℕ) : ℝ) := by
          rw [hM_eq]
          exact_mod_cast (show min s (min (2 * d - 2 - s) (d - 1)) ≤ min s (k - s) by omega)
        have hfact : (s : ℝ) ^ (2 * p) * (1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p))) =
            (s : ℝ) ^ (2 * p) - (s : ℝ) ^ 2 * (k : ℝ) ^ (2 * (p - 1)) := by
          rw [mul_sub, mul_one, Real.div_rpow hs_pos.le hk_pos.le,
            show 2 * (p - 1) = -(2 * (1 - p)) by ring, Real.rpow_neg hk_pos.le, div_eq_mul_inv,
            ← mul_assoc, ← Real.rpow_add hs_pos,
            show 2 * p + 2 * (1 - p) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
        have hmin_nn : 0 ≤ (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) := by
          rw [hM_eq]; exact Nat.cast_nonneg _
        have hmul : (1 - (k : ℝ) ^ (2 * (p - 1))) * (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) ≤
            (min s (min (2 * d - 2 - s) (d - 1)) : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1m_lt1.le hmin_nn
          rwa [one_mul] at this
        dsimp only [k] at hmain hfact hmul
        linarith
      by_cases hhalf : 2 * s ≤ k
      · have hmin : min s (k - s) = s := min_eq_left (by omega)
        rw [hmin]
        by_cases hss1 : (s : ℝ) ≤ s1
        · have hr1 : ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) < 1 - (2 : ℝ) ^ (1 - 2 * p) := by
            have hsk_lt : (s : ℝ) / (k : ℝ) < (1 - (2 : ℝ) ^ (1 - 2 * p)) ^ (1 / (2 * (1 - p))) := by
              have h1 : s1 / (1 - (2 : ℝ) ^ (1 - 2 * p)) ^ (1 / (2 * (1 - p))) < (k : ℝ) :=
                lt_of_le_of_lt (le_max_right _ _) hk_gt.1
              have hden : 0 < (1 - (2 : ℝ) ^ (1 - 2 * p)) ^ (1 / (2 * (1 - p))) :=
                Real.rpow_pos_of_pos (by linarith) _
              rw [div_lt_iff₀ hk_pos]
              have h2 := (div_lt_iff₀ hden).mp h1
              linarith
            have hpow := Real.rpow_lt_rpow (by positivity) hsk_lt h2_1mp_pos
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h2_1mp_pos.ne', Real.rpow_one] at hpow
            exact hpow
          have h2le : (s : ℝ) ^ (1 - 2 * p) ≤ (2 : ℝ) ^ (1 - 2 * p) := by
            rw [show 1 - 2 * p = -(2 * p - 1) by ring, Real.rpow_neg hs_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hs2) h2p1_pos.le)
          have hlt := mul_lt_mul_of_pos_left
            (show (s : ℝ) ^ (1 - 2 * p) < 1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) by linarith)
            (Real.rpow_pos_of_pos hs_pos (2 * p))
          rwa [← Real.rpow_add hs_pos, show 2 * p + (1 - 2 * p) = 1 by ring, Real.rpow_one] at hlt
        · push Not at hss1
          have hr1 : ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) ≤ (2 : ℝ) ^ (-(2 * (1 - p))) := by
            have hle : (s : ℝ) / (k : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ hk_pos]
              have h2s : 2 * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhalf
              linarith
            calc ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) ≤ (1 / 2 : ℝ) ^ (2 * (1 - p)) :=
                  Real.rpow_le_rpow (by positivity) hle h2_1mp_pos.le
              _ = (2 : ℝ) ^ (-(2 * (1 - p))) := by
                  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
          have hs_gt : 2 / (1 - (2 : ℝ) ^ (-(2 * (1 - p)))) < (s : ℝ) ^ (2 * p - 1) := by
            have hpow := Real.rpow_lt_rpow hs1_pos.le hss1 h2p1_pos
            dsimp only [s1] at hpow
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h2p1_pos.ne', Real.rpow_one] at hpow
          have hfac : 0 < 1 - (2 : ℝ) ^ (-(2 * (1 - p))) := by linarith
          have hprod : 1 < (s : ℝ) ^ (2 * p - 1) * (1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p))) := by
            have h1 := (div_lt_iff₀ hfac).mp hs_gt
            have h2 := mul_le_mul_of_nonneg_left
              (show 1 - (2 : ℝ) ^ (-(2 * (1 - p))) ≤ 1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) by linarith)
              (Real.rpow_nonneg hs_pos.le (2 * p - 1))
            linarith
          have hmul := mul_lt_mul_of_pos_left hprod hs_pos
          rw [mul_one, ← mul_assoc] at hmul
          have hpow_s : (s : ℝ) * (s : ℝ) ^ (2 * p - 1) = (s : ℝ) ^ (2 * p) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (s : ℝ)]
            rw [← Real.rpow_add hs_pos]; congr 1; ring
          rwa [hpow_s] at hmul
      · have hmin : min s (k - s) = k - s := min_eq_right (by omega)
        rw [hmin]
        set t : ℕ := k - s
        have ht_pos : (0 : ℝ) < (t : ℝ) := by
          exact_mod_cast (show 0 < t by omega)
        have hs_ge : (k : ℝ) / 2 ≤ (s : ℝ) := by
          have : k < 2 * s := by omega
          have : (k : ℝ) < 2 * (s : ℝ) := by exact_mod_cast this
          linarith
        have hconc : ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) ≤ 1 - 2 * (1 - p) * ((t : ℝ) / (k : ℝ)) := by
          have hrew : (s : ℝ) / (k : ℝ) = 1 - (t : ℝ) / (k : ℝ) := by
            have hst : (s : ℝ) + (t : ℝ) = (k : ℝ) := by exact_mod_cast (show s + t = k by omega)
            field_simp [hk_pos.ne']; linarith
          rw [hrew]
          exact one_sub_rpow_le h2_1mp_pos h2_1mp_lt1 (by positivity)
            (by rw [div_le_one hk_pos]; exact_mod_cast (show t ≤ k by omega))
        have hpow_ge : ((k : ℝ) / 2) ^ (2 * p) ≤ (s : ℝ) ^ (2 * p) :=
          Real.rpow_le_rpow (by positivity) hs_ge (by linarith)
        have h1 := mul_le_mul hpow_ge
          (show 2 * (1 - p) * ((t : ℝ) / (k : ℝ)) ≤ 1 - ((s : ℝ) / (k : ℝ)) ^ (2 * (1 - p)) by linarith)
          (by positivity) (Real.rpow_nonneg hs_pos.le _)
        have hident : ((k : ℝ) / 2) ^ (2 * p) * (2 * (1 - p) * ((t : ℝ) / (k : ℝ))) =
            c1 * (k : ℝ) ^ (2 * p - 1) * (t : ℝ) := by
          dsimp only [c1]
          rw [Real.div_rpow hk_pos.le (by norm_num), Real.rpow_sub hk_pos, Real.rpow_one]
          field_simp [hk_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * p)).ne']
        have hc1k : 1 < c1 * (k : ℝ) ^ (2 * p - 1) := by
          have h := Real.rpow_lt_rpow (by positivity) hk_gt.2 h2p1_pos
          dsimp only [kB] at h
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2p1_pos.ne', Real.rpow_one] at h
          exact (div_lt_iff₀ hc1_pos).mp h |> fun h' => by linarith
        nlinarith
    have hprop := proposition4_cross_polytope_star_proof d hd4 p hp1 hp2 hcond
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2⟩ := hprop
    exact ⟨h1, h2⟩

end GilbertSteiner.LowerBound
