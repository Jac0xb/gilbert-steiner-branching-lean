module

public import GilbertSteiner.Defs
public import GilbertSteiner.LocalOpt
public import GilbertSteiner.GaussianSpectral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Polynomial Upper Bounds for Gilbert–Steiner Branching Degrees (Theorem 1)

Proves all three parts of Theorem 1 of `scout_arxiv_gilbert_steiner.md`:
- **Lemma 1 (`pairwise_scale_sep`):** `⟪v_i, v_j⟫ ≤ p * (b_j / b_i)^(1 - p)` for `b_i ≥ b_j > 0`.
- **Theorem 1a (`theorem1_bounded_ratio_outDeg_bound_proof`):** Sharp equal/bounded-ratio out-degree bound.
- **Theorem 1b (`theorem1_single_source_equal_mass_deg_bound_proof`):** Single-source tree bound `deg O ≤ 1 + (√(2π d) / 2^p)^{1/(1-p)}`.
- **Theorem 1c (`theorem1_general_deg_bound_proof`):** Degree-2 Delsarte bound across `L(d, p)` dyadic-shell congruence classes, proving `deg O ≤ 2 L (24 + 4 ln d) (2π)^{(2p-1)/(2(1-p))} d^{1/(2(1-p))}`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace GilbertSteiner.UpperBound

open GilbertSteiner
open GilbertSteiner.LocalOpt
open GilbertSteiner.GaussianSpectral

/-! ### 1. Lemma 1: Pairwise Scale-Separation Bound -/

/-- Subadditivity `(1 + x)^q ≤ 1 + x^q` for `0 < q < 1` and `x ≥ 0`. -/
private lemma one_add_rpow_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    (1 + x) ^ q ≤ 1 + x ^ q := by
  have h1x : 0 < 1 + x := by linarith
  have ha1 : 1 / (1 + x) ≤ (1 / (1 + x)) ^ q := by
    have h0 : 0 ≤ 1 / (1 + x) := by positivity
    have hle : 1 / (1 + x) ≤ 1 := by rw [div_le_one h1x]; linarith
    exact Real.rpow_le_rpow_of_exponent_ge' h0 hle hq0.le hq1.le |> fun h => by
      simpa only [Real.rpow_one] using h
  have ha2 : x / (1 + x) ≤ (x / (1 + x)) ^ q := by
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hq0.ne']
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have h0 : 0 ≤ x / (1 + x) := by positivity
      have hle : x / (1 + x) ≤ 1 := by rw [div_le_one h1x]; linarith
      exact Real.rpow_le_rpow_of_exponent_ge' h0 hle hq0.le hq1.le |> fun h => by
        simpa only [Real.rpow_one] using h
  have hsum : (1 : ℝ) ≤ (1 + x ^ q) / (1 + x) ^ q := by
    have h1 : (1 / (1 + x)) ^ q = 1 / (1 + x) ^ q := by
      rw [Real.div_rpow zero_le_one h1x.le, Real.one_rpow]
    have h2 : (x / (1 + x)) ^ q = x ^ q / (1 + x) ^ q :=
      Real.div_rpow hx h1x.le q
    rw [h1] at ha1
    rw [h2] at ha2
    have : 1 / (1 + x) + x / (1 + x) = 1 := by field_simp [h1x.ne']
    have : 1 / (1 + x) ^ q + x ^ q / (1 + x) ^ q = (1 + x ^ q) / (1 + x) ^ q := by ring
    linarith
  have hden : 0 < (1 + x) ^ q := Real.rpow_pos_of_pos h1x q
  exact (one_le_div hden).mp hsum

/-- Key inequality `(1 + t)^(2p) ≤ 1 + 2pt + t^(2p)` for `1/2 < p < 1` and `t ≥ 0`. -/
private lemma rpow_two_mul_le {p t : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (ht : 0 ≤ t) :
    (1 + t) ^ (2 * p) ≤ 1 + 2 * p * t + t ^ (2 * p) := by
  let h : ℝ → ℝ := fun x => 1 + 2 * p * x + x ^ (2 * p) - (1 + x) ^ (2 * p)
  have h2p0 : 0 < 2 * p := by linarith
  have hq0 : 0 < 2 * p - 1 := by linarith
  have hq1 : 2 * p - 1 < 1 := by linarith
  have hcont : ContinuousOn h (Set.Ici 0) := by
    refine (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_id.rpow_const fun _ _ => Or.inr h2p0.le)).sub ?_)
    exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr h2p0.le
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt h (2 * p * (1 + x ^ (2 * p - 1) - (1 + x) ^ (2 * p - 1))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have h1x_pos : 0 < 1 + x := by linarith
    have d1 : HasDerivAt (fun y : ℝ => 1 + 2 * p * y) (2 * p) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + 2 * p * y) (0 + 2 * p * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 * p))
      rwa [zero_add, mul_one] at h1
    have d2 : HasDerivAt (fun y : ℝ => y ^ (2 * p)) (2 * p * x ^ (2 * p - 1)) x := by
      have := Real.hasDerivAt_rpow_const (p := 2 * p) (x := x) (Or.inl hx_pos.ne')
      simpa [mul_comm] using this
    have d3 : HasDerivAt (fun y : ℝ => (1 + y) ^ (2 * p)) (2 * p * (1 + x) ^ (2 * p - 1)) x := by
      have d1a : HasDerivAt (fun y : ℝ => 1 + y) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      have hcomp : HasDerivAt (fun y : ℝ => (1 + y) ^ (2 * p))
          (2 * p * (1 + x) ^ (2 * p - 1) * (0 + 1)) x :=
        (Real.hasDerivAt_rpow_const (p := 2 * p) (x := 1 + x) (Or.inl h1x_pos.ne')).comp x d1a
      convert hcomp using 1; ring
    have dsum := (d1.add d2).sub d3
    convert dsum using 1; ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro x hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Ici] at hx
      have hsub := one_add_rpow_le hq0 hq1 (le_of_lt hx)
      exact mul_nonneg h2p0.le (by linarith)
  have h0_le : h 0 ≤ h t := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h0_eq : h 0 = 0 := by simp [h, Real.zero_rpow h2p0.ne']
  dsimp only [h] at h0_le
  linarith

/-- **Lemma 1 (Pairwise Scale-Separation Bound, Eq. (7)):**
For `1/2 < p < 1`, unit vectors `v₁, v₂`, positive masses `0 < b₂ ≤ b₁`, and subset-merge
inequality `‖b₁^p • v₁ + b₂^p • v₂‖ ≤ (b₁ + b₂)^p`, we have
`⟪v₁, v₂⟫_ℝ ≤ p * (b₂ / b₁)^(1 - p)`. -/
lemma pairwise_scale_sep {d : ℕ} {p b₁ b₂ : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hb₂ : 0 < b₂) (hb12 : b₂ ≤ b₁)
    {v₁ v₂ : Rn d} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hmerge : ‖b₁ ^ p • v₁ + b₂ ^ p • v₂‖ ≤ (b₁ + b₂) ^ p) :
    ⟪v₁, v₂⟫_ℝ ≤ p * (b₂ / b₁) ^ (1 - p) := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb12
  have hp0 : 0 < p := by linarith
  have hsq : ‖b₁ ^ p • v₁ + b₂ ^ p • v₂‖ ^ 2 ≤ ((b₁ + b₂) ^ p) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmerge 2
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hb₁ p), abs_of_pos (Real.rpow_pos_of_pos hb₂ p),
    hv₁, hv₂, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right] at hsq
  have hrpow2 : ∀ x : ℝ, 0 < x → (x ^ p) ^ 2 = x ^ (2 * p) := fun x hx => by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le, mul_comm]
  rw [hrpow2 b₁ hb₁, hrpow2 b₂ hb₂, hrpow2 (b₁ + b₂) (by linarith)] at hsq
  set t : ℝ := b₂ / b₁
  have ht_pos : 0 < t := div_pos hb₂ hb₁
  have hb2_eq : b₂ = b₁ * t := by dsimp only [t]; field_simp [hb₁.ne']
  have hb12_eq : b₁ + b₂ = b₁ * (1 + t) := by rw [hb2_eq]; ring
  rw [hb12_eq, hb2_eq,
    Real.mul_rpow hb₁.le ht_pos.le, Real.mul_rpow hb₁.le ht_pos.le,
    Real.mul_rpow hb₁.le (by linarith : 0 ≤ 1 + t)] at hsq
  have hb1_2p_pos : 0 < b₁ ^ (2 * p) := Real.rpow_pos_of_pos hb₁ (2 * p)
  have hb1_sq : b₁ ^ p * b₁ ^ p = b₁ ^ (2 * p) := by
    rw [← Real.rpow_add hb₁]; congr 1; ring
  have hfact : b₁ ^ (2 * p) * (1 + 2 * t ^ p * ⟪v₁, v₂⟫_ℝ + t ^ (2 * p)) ≤
      b₁ ^ (2 * p) * (1 + t) ^ (2 * p) := by
    calc b₁ ^ (2 * p) * (1 + 2 * t ^ p * ⟪v₁, v₂⟫_ℝ + t ^ (2 * p))
        = b₁ ^ (2 * p) + 2 * (b₁ ^ p * (b₁ ^ p * t ^ p) * ⟪v₁, v₂⟫_ℝ) + b₁ ^ (2 * p) * t ^ (2 * p) := by
          rw [← hb1_sq]; ring
      _ ≤ b₁ ^ (2 * p) * (1 + t) ^ (2 * p) := by linarith
  have hdiv : 1 + 2 * t ^ p * ⟪v₁, v₂⟫_ℝ + t ^ (2 * p) ≤ (1 + t) ^ (2 * p) :=
    le_of_mul_le_mul_left hfact hb1_2p_pos
  have hsub := rpow_two_mul_le hp1 hp2 ht_pos.le
  have h2t : 2 * t ^ p * ⟪v₁, v₂⟫_ℝ ≤ 2 * p * t := by linarith
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have htrpow : t = t ^ p * t ^ (1 - p) := by
    rw [← Real.rpow_add ht_pos]; simp
  have h2t' : 2 * t ^ p * ⟪v₁, v₂⟫_ℝ ≤ 2 * t ^ p * (p * t ^ (1 - p)) := by
    calc 2 * t ^ p * ⟪v₁, v₂⟫_ℝ ≤ 2 * p * t := h2t
      _ = 2 * p * (t ^ p * t ^ (1 - p)) := by rw [← htrpow]
      _ = 2 * t ^ p * (p * t ^ (1 - p)) := by ring
  exact le_of_mul_le_mul_left h2t' (by positivity)

/-! ### 2. Theorems 1a and 1b -/

/-- **Theorem 1a (Bounded-Ratio Out-Degree Upper Bound, Eq. (1)).** -/
theorem theorem1_bounded_ratio_outDeg_bound_proof (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (α : ℝ) (hα : 1 ≤ α)
    (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d)
    (hG : IsLocallyOptimal G μ p) (hRatio : HasBoundedOutMassRatio G O α) :
    (G.outDeg O : ℝ) ≤
      (α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ))) ^ (1 / (1 - p)) := by
  let ι := {e : Rn d × Rn d // e ∈ G.outEdges O}
  have hcard : Fintype.card ι = G.outDeg O := Fintype.card_coe (G.outEdges O)
  rw [← hcard]
  have hp0 : 0 < p := by linarith
  refine gaussian_halfspace_card_bound (by omega : 1 ≤ d) hp0 hp2 hα
    (v := fun i : ι => unitDir O i.1.2)
    (hv := fun i => norm_unitDir (by
      have hi := mem_outEdges_iff.mp i.2
      have hne : i.1.1 ≠ i.1.2 := G.non_loop i.1 hi.1
      intro h; exact hne (hi.2.trans h)))
    (b := fun i : ι => G.flow i.1)
    (hb_pos := fun i => G.flow_pos i.1 (mem_outEdges_iff.mp i.2).1)
    (hRatio := fun i j => hRatio i.1 i.2 j.1 j.2)
    (hM := fun S => ?_)
  classical
  let S' : Finset (Rn d × Rn d) := S.image Subtype.val
  have hS'_sub : S' ⊆ G.outEdges O := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact a.2
  have hmerge := subset_merge_out hp0 hG O S' hS'_sub
  have hsum1 : ∑ i ∈ S, (G.flow i.1) ^ p • unitDir O i.1.2 =
      ∑ e ∈ S', (G.flow e) ^ p • unitDir O e.2 := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  have hsum2 : ∑ i ∈ S, G.flow i.1 = ∑ e ∈ S', G.flow e := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  rw [hsum1, hsum2]
  exact hmerge

/-- **Theorem 1b (Single-Source Equal-Mass Upper Bound, Eq. (2)).** -/
theorem theorem1_single_source_equal_mass_deg_bound_proof (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsSingleSource μ → IsGlobalMinimizer G μ p → μ O = 0 → HasEqualOutMasses G O →
      (G.deg O : ℝ) ≤
        1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p))) ∧
    BddAbove (achievedEqualMassDegrees d p) ∧
    (maxEqualMassBranchingDeg d p : ℝ) ≤
      1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsSingleSource μ → IsGlobalMinimizer G μ p → μ O = 0 → HasEqualOutMasses G O →
      (G.deg O : ℝ) ≤
        1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) := by
    intro μ G O hSS hG _hInt hEq
    have hin : G.inDeg O ≤ 1 :=
      inDeg_le_one_of_singleSource_globalMinimizer hp0 hp2 hSS hG O
    have hRat : HasBoundedOutMassRatio G O 1 := fun e₁ h₁ e₂ h₂ => by
      rw [one_mul, hEq e₁ h₁ e₂ h₂]
    have hout := theorem1_bounded_ratio_outDeg_bound_proof d hd p hp1 hp2 1 le_rfl μ G O
      (isGlobalMinimizer_isLocallyOptimal hG) hRat
    rw [Real.one_rpow, one_div, inv_mul_eq_div] at hout
    have hdeg : (G.deg O : ℝ) = (G.inDeg O : ℝ) + (G.outDeg O : ℝ) := by
      unfold GSNetwork.deg; push_cast; rfl
    have hinR : (G.inDeg O : ℝ) ≤ 1 := by exact_mod_cast hin
    linarith
  set B : ℝ := 1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p))
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) :=
      Real.rpow_nonneg (by positivity) _
    linarith
  have hbdd : BddAbove (achievedEqualMassDegrees d p) := by
    refine ⟨Nat.floor B, fun k hk => ?_⟩
    rcases hk with ⟨μ, G, O, hSS, hG, hBr, hEq, rfl⟩
    exact Nat.le_floor (hpt μ G O hSS hG hBr.1 hEq)
  refine ⟨hpt, hbdd, ?_⟩
  by_cases hne : (achievedEqualMassDegrees d p).Nonempty
  · have hmem : maxEqualMassBranchingDeg d p ∈ achievedEqualMassDegrees d p :=
      Nat.sSup_mem hne hbdd
    rcases hmem with ⟨μ, G, O, hSS, hG, hBr, hEq, hdeg⟩
    rw [← hdeg]
    exact hpt μ G O hSS hG hBr.1 hEq
  · unfold maxEqualMassBranchingDeg
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa [csSup_empty] using hB_nn

/-! ### 3. Step 4: Dyadic-Shell Delsarte Bound & Theorem 1c -/

/-- Direct coordinate diagonal Cauchy–Schwarz lower bound (no eigenvalues required):
for any finite set `S` of unit vectors in `ℝ^d` (`d ≥ 1`),
`(|S|^2 / d) ≤ ∑_{i ∈ S} ∑_{j ∈ S} ⟪v i, v j⟫^2`. -/
private lemma gram_frob_lower_bound {d : ℕ} (hd : 1 ≤ d) {α : Type*} (S : Finset α)
    (v : α → Rn d) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫_ℝ ^ 2 := by
  let M : Fin d → Fin d → ℝ := fun a b => ∑ i ∈ S, (v i).ofLp a * (v i).ofLp b
  have hfrob : ∑ i ∈ S, ∑ j ∈ S, ⟪v i, v j⟫_ℝ ^ 2 = ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 := by
    have hinner : ∀ i j, ⟪v i, v j⟫_ℝ ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, ((v i).ofLp a * (v i).ofLp b) * ((v j).ofLp a * (v j).ofLp b) := by
      intro i j
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hinner]
    calc ∑ i ∈ S, ∑ j ∈ S, ∑ a : Fin d, ∑ b : Fin d,
            ((v i).ofLp a * (v i).ofLp b) * ((v j).ofLp a * (v j).ofLp b)
        = ∑ i ∈ S, ∑ a : Fin d, ∑ b : Fin d, ∑ j ∈ S,
            ((v i).ofLp a * (v i).ofLp b) * ((v j).ofLp a * (v j).ofLp b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ i ∈ S, ∑ j ∈ S,
            ((v i).ofLp a * (v i).ofLp b) * ((v j).ofLp a * (v j).ofLp b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp only [M]; rw [sq, Finset.sum_mul_sum]
  have hdiag_le : ∑ a : Fin d, (M a a) ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 :=
    Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (fun b _ => sq_nonneg (M a b)) (Finset.mem_univ a)
  have htr : ∑ a : Fin d, M a a = (S.card : ℝ) := by
    dsimp only [M]
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ S, ∑ a : Fin d, (v i).ofLp a * (v i).ofLp a = 1 := fun i hi => by
      have h := hv i hi
      have hsq : ‖v i‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
    rw [Finset.sum_congr rfl h1]
    simp
  have hcs : (∑ a : Fin d, M a a) ^ 2 ≤ (d : ℝ) * ∑ a : Fin d, (M a a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun a => M a a)
    simpa [Fintype.card_fin] using h
  rw [htr] at hcs
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [hfrob, div_le_iff₀ hd_pos]
  have hmul : (d : ℝ) * ∑ a : Fin d, (M a a) ^ 2 ≤ (d : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 :=
    mul_le_mul_of_nonneg_left hdiag_le hd_pos.le
  linarith

/-- Out-degree general polynomial bound (half of Eq. (3)):
for `d ≥ 2`, `1/2 < p < 1`, `IsLocallyOptimal G μ p`, and any `O : Rn d`:
`G.outDeg O ≤ L(d, p) * (24 + 4 ln d) * (2π)^{(2p-1)/(2(1-p))} * d^{1/(2(1-p))}`. -/
private lemma outDeg_general_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d)
    (hG : IsLocallyOptimal G μ p) :
    (G.outDeg O : ℝ) ≤
      (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
        (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p))) := by
  classical
  have hp0 : 0 < p := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have h2pm1 : 0 < 2 * p - 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set L : ℕ := dyadicClasses d p
  have hL_pos : 0 < L := by dsimp only [L, dyadicClasses]; omega
  have hL_ge2 : 2 ≤ L := by
    dsimp only [L, dyadicClasses]
    have h2pd : (2 : ℝ) < 2 * p * (d : ℝ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hlog_pos : 0 < Real.logb 2 (2 * p * (d : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hceil_pos : 1 ≤ Nat.ceil (Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hlog_pos h1mp)).ne'
    omega
  -- Define dyadic shell index `shell e = -Int.ceil (Real.logb 2 (G.flow e))`
  -- so `2 ^ (-(shell e + 1)) < G.flow e ≤ 2 ^ (-shell e)`
  let shell : Rn d × Rn d → ℤ := fun e => -Int.ceil (Real.logb 2 (G.flow e))
  have hshell_bounds : ∀ e ∈ G.outEdges O,
      (2 : ℝ) ^ ((-(shell e) - 1 : ℤ) : ℝ) < G.flow e ∧
      G.flow e ≤ (2 : ℝ) ^ ((-(shell e) : ℤ) : ℝ) := by
    intro e he
    have hf_pos : 0 < G.flow e := G.flow_pos e (mem_outEdges_iff.mp he).1
    set m : ℤ := Int.ceil (Real.logb 2 (G.flow e))
    have hneg : -(shell e) = m := neg_neg m
    rw [hneg]
    have hle : Real.logb 2 (G.flow e) ≤ (m : ℝ) := Int.le_ceil _
    have hlt : (m : ℝ) - 1 < Real.logb 2 (G.flow e) := by
      have := Int.ceil_lt_add_one (Real.logb 2 (G.flow e))
      linarith
    have h2log : (2 : ℝ) ^ Real.logb 2 (G.flow e) = G.flow e :=
      Real.rpow_logb (by norm_num) (by norm_num) hf_pos
    constructor
    · rw [← h2log]
      have hcast : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; rfl
      rw [hcast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    · rw [← h2log]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  -- Unit directions on `G.outEdges O`
  let v : Rn d × Rn d → Rn d := fun e => unitDir O e.2
  have hv_norm : ∀ e ∈ G.outEdges O, ‖v e‖ = 1 := fun e he =>
    norm_unitDir (by have h := mem_outEdges_iff.mp he; rw [← h.2]; exact G.non_loop e h.1)
  -- Partition `G.outEdges O` into `L` congruence classes modulo `L`
  let cls : Fin L → Finset (Rn d × Rn d) := fun a =>
    (G.outEdges O).filter fun e => shell e % (L : ℤ) = (a.1 : ℤ)
  have hpart : G.outEdges O = Finset.univ.biUnion cls := by
    ext e
    simp only [cls, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · intro he
      have hL_z : (0 : ℤ) < (L : ℤ) := by positivity
      have hmod_nn : 0 ≤ shell e % (L : ℤ) := Int.emod_nonneg _ hL_z.ne'
      have hmod_lt : shell e % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hL_z
      refine ⟨⟨(shell e % (L : ℤ)).toNat, by omega⟩, he, ?_⟩
      exact (Int.toNat_of_nonneg hmod_nn).symm
    · rintro ⟨_, he, _⟩; exact he
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) cls := by
    intro a _ b _ hab
    change Disjoint (cls a) (cls b)
    rw [Finset.disjoint_left]
    intro e ha hb
    simp only [cls, Finset.mem_filter] at ha hb
    have : (a.1 : ℤ) = (b.1 : ℤ) := ha.2.symm.trans hb.2
    exact hab (Fin.ext (by omega))
  -- Bound each congruence class `cls a`
  set M_cls : ℝ := (24 + 4 * Real.log (d : ℝ)) *
    (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p)))
  have hcls_bound : ∀ a : Fin L, ((cls a).card : ℝ) ≤ M_cls := by
    intro a
    set Va : Finset (Rn d × Rn d) := cls a
    have hVa_sub : Va ⊆ G.outEdges O := Finset.filter_subset _ _
    by_cases hVa0 : Va.card = 0
    · rw [hVa0, Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
      have hfac1 : 0 ≤ 24 + 4 * Real.log (d : ℝ) := by linarith
      have hfac2 : 0 ≤ (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) :=
        Real.rpow_nonneg (by positivity) _
      have hfac3 : 0 ≤ (d : ℝ) ^ (1 / (2 * (1 - p))) := Real.rpow_nonneg hd_pos.le _
      exact mul_nonneg (mul_nonneg hfac1 hfac2) hfac3
    · have hKa_pos : (0 : ℝ) < (Va.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVa0)
      -- Quadratic polynomial `f x = (x + 1) * (x - 1 / (2 * d)) = x^2 + (1 - 1 / (2 * d)) * x - 1 / (2 * d)`
      let f : ℝ → ℝ := fun x => x ^ 2 + (1 - 1 / (2 * (d : ℝ))) * x - 1 / (2 * (d : ℝ))
      have hf_factor : ∀ x : ℝ, f x = (x + 1) * (x - 1 / (2 * (d : ℝ))) := fun x => by
        dsimp only [f]; ring
      -- Lower bound: `∑_{i, j ∈ Va} f(⟪v i, v j⟫) ≥ Ka^2 / (2 * d)`
      have hlb : (Va.card : ℝ) ^ 2 / (2 * (d : ℝ)) ≤ ∑ i ∈ Va, ∑ j ∈ Va, f ⟪v i, v j⟫_ℝ := by
        have hfrob := gram_frob_lower_bound (by omega : 1 ≤ d) Va v (fun i hi => hv_norm i (hVa_sub hi))
        have hlin_nn : 0 ≤ ∑ i ∈ Va, ∑ j ∈ Va, ⟪v i, v j⟫_ℝ := by
          have : ∑ i ∈ Va, ∑ j ∈ Va, ⟪v i, v j⟫_ℝ = ‖∑ i ∈ Va, v i‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
          rw [this]; exact sq_nonneg _
        have hcoef_nn : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have : 1 / (2 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        have hexp : ∑ i ∈ Va, ∑ j ∈ Va, f ⟪v i, v j⟫_ℝ =
            (∑ i ∈ Va, ∑ j ∈ Va, ⟪v i, v j⟫_ℝ ^ 2) +
            (1 - 1 / (2 * (d : ℝ))) * (∑ i ∈ Va, ∑ j ∈ Va, ⟪v i, v j⟫_ℝ) -
            (Va.card : ℝ) ^ 2 / (2 * (d : ℝ)) := by
          dsimp only [f]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hexp]
        have hmul_nn : 0 ≤ (1 - 1 / (2 * (d : ℝ))) * (∑ i ∈ Va, ∑ j ∈ Va, ⟪v i, v j⟫_ℝ) :=
          mul_nonneg hcoef_nn hlin_nn
        have hhalf : (Va.card : ℝ) ^ 2 / (d : ℝ) - (Va.card : ℝ) ^ 2 / (2 * (d : ℝ)) =
            (Va.card : ℝ) ^ 2 / (2 * (d : ℝ)) := by ring
        linarith
      -- Partition `Va` into shells `B t := Va.filter (fun e => shell e = t)`
      let shells : Finset ℤ := Va.image shell
      let B : ℤ → Finset (Rn d × Rn d) := fun t => Va.filter fun e => shell e = t
      have hVa_part : Va = shells.biUnion B := by
        ext e
        simp only [shells, B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h => ⟨shell e, ⟨e, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hB_disj : Set.PairwiseDisjoint (shells : Set ℤ) B := by
        intro t₁ _ t₂ _ hne
        change Disjoint (B t₁) (B t₂)
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [B, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      -- Cross-shell pairs have `f(⟪v i, v j⟫) ≤ 0`
      have hcross : ∀ t₁ ∈ shells, ∀ t₂ ∈ shells, t₁ ≠ t₂ →
          ∀ i ∈ B t₁, ∀ j ∈ B t₂, f ⟪v i, v j⟫_ℝ ≤ 0 := by
        intro t₁ _ t₂ _ htne i hi j hj
        have hiV : i ∈ Va := (Finset.mem_filter.mp hi).1
        have hjV : j ∈ Va := (Finset.mem_filter.mp hj).1
        have hri : shell i = t₁ := (Finset.mem_filter.mp hi).2
        have hrj : shell j = t₂ := (Finset.mem_filter.mp hj).2
        have hiO : i ∈ G.outEdges O := hVa_sub hiV
        have hjO : j ∈ G.outEdges O := hVa_sub hjV
        have hmodi : t₁ % (L : ℤ) = (a.1 : ℤ) := hri ▸ (Finset.mem_filter.mp hiV).2
        have hmodj : t₂ % (L : ℤ) = (a.1 : ℤ) := hrj ▸ (Finset.mem_filter.mp hjV).2
        have hne_ij : i ≠ j := fun heq => htne (hri.symm.trans ((congrArg shell heq).trans hrj))
        -- Show `⟪v i, v j⟫ ≤ 1 / (2 * d)` by WLOG ordering `t₁ < t₂` vs `t₂ < t₁`
        have hinner_le : ⟪v i, v j⟫_ℝ ≤ 1 / (2 * (d : ℝ)) := by
          have hsep : ∀ x y : Rn d × Rn d, x ∈ G.outEdges O → y ∈ G.outEdges O → x ≠ y →
              shell x + (L : ℤ) ≤ shell y → ⟪v x, v y⟫_ℝ ≤ 1 / (2 * (d : ℝ)) := by
            intro x y hxO hyO hxy hgap
            have hx_b := hshell_bounds x hxO
            have hy_b := hshell_bounds y hyO
            have hfx_pos : 0 < G.flow x := G.flow_pos x (mem_outEdges_iff.mp hxO).1
            have hfy_pos : 0 < G.flow y := G.flow_pos y (mem_outEdges_iff.mp hyO).1
            -- `G.flow y / G.flow x < 2^(-(L - 1)) ≤ (2 * p * d)^(-1 / (1 - p))`
            have hexp_le : (-(shell y) : ℤ) - (-(shell x) - 1 : ℤ) ≤ -((L - 1 : ℕ) : ℤ) := by omega
            have hrat_lt : G.flow y / G.flow x < (2 : ℝ) ^ (-((L - 1 : ℕ) : ℝ)) := by
              calc G.flow y / G.flow x
                  < (2 : ℝ) ^ ((-(shell y) : ℤ) : ℝ) / (2 : ℝ) ^ ((-(shell x) - 1 : ℤ) : ℝ) := by
                    calc G.flow y / G.flow x ≤ (2 : ℝ) ^ ((-(shell y) : ℤ) : ℝ) / G.flow x :=
                          div_le_div_of_nonneg_right hy_b.2 hfx_pos.le
                      _ < (2 : ℝ) ^ ((-(shell y) : ℤ) : ℝ) / (2 : ℝ) ^ ((-(shell x) - 1 : ℤ) : ℝ) :=
                          div_lt_div_of_pos_left (Real.rpow_pos_of_pos (by norm_num) _)
                            (Real.rpow_pos_of_pos (by norm_num) _) hx_b.1
                _ = (2 : ℝ) ^ (((-(shell y) : ℤ) : ℝ) - ((-(shell x) - 1 : ℤ) : ℝ)) :=
                    (Real.rpow_sub (by norm_num) _ _).symm
                _ ≤ (2 : ℝ) ^ (-((L - 1 : ℕ) : ℝ)) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                    exact_mod_cast hexp_le
            have hLm1_ge : Real.logb 2 (2 * p * (d : ℝ)) / (1 - p) ≤ ((L - 1 : ℕ) : ℝ) := by
              have hLdef : L - 1 = Nat.ceil (Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)) := by
                dsimp only [L, dyadicClasses]; omega
              rw [hLdef]
              exact Nat.le_ceil _
            have h2pd_pos : 0 < 2 * p * (d : ℝ) := by positivity
            have hpow_le : (2 : ℝ) ^ (-((L - 1 : ℕ) : ℝ)) ≤ (2 * p * (d : ℝ)) ^ (-(1 / (1 - p))) := by
              have h1 : (2 : ℝ) ^ (-((L - 1 : ℕ) : ℝ)) ≤
                  (2 : ℝ) ^ (-(Real.logb 2 (2 * p * (d : ℝ)) / (1 - p))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hLm1_ge)
              have h2 : (2 : ℝ) ^ (-(Real.logb 2 (2 * p * (d : ℝ)) / (1 - p))) =
                  (2 * p * (d : ℝ)) ^ (-(1 / (1 - p))) := by
                rw [show -(Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)) =
                    Real.logb 2 (2 * p * (d : ℝ)) * (-(1 / (1 - p))) by ring,
                  Real.rpow_mul (by norm_num),
                  Real.rpow_logb (by norm_num) (by norm_num) h2pd_pos]
              linarith
            have hfy_le_fx : G.flow y ≤ G.flow x := by
              have h1 : (2 : ℝ) ^ (-((L - 1 : ℕ) : ℝ)) ≤ 1 := by
                have : -((L - 1 : ℕ) : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (L - 1)]
                exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans_eq (Real.rpow_zero _)
              exact (div_le_one hfx_pos).mp (hrat_lt.le.trans h1)
            have hmerge := subset_merge_out hp0 hG O {x, y} (by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
            rw [Finset.sum_pair hxy, Finset.sum_pair hxy] at hmerge
            have hsep_xy := pairwise_scale_sep hp1 hp2 hfy_pos hfy_le_fx
              (hv_norm x hxO) (hv_norm y hyO) hmerge
            have hpow1mp : (G.flow y / G.flow x) ^ (1 - p) ≤ (2 * p * (d : ℝ))⁻¹ := by
              calc (G.flow y / G.flow x) ^ (1 - p)
                  ≤ ((2 * p * (d : ℝ)) ^ (-(1 / (1 - p)))) ^ (1 - p) :=
                    Real.rpow_le_rpow (by positivity) (hrat_lt.le.trans hpow_le) h1mp.le
                _ = (2 * p * (d : ℝ)) ^ (-(1 / (1 - p)) * (1 - p)) :=
                    (Real.rpow_mul h2pd_pos.le _ _).symm
                _ = (2 * p * (d : ℝ))⁻¹ := by
                    rw [show -(1 / (1 - p)) * (1 - p) = -1 by field_simp [h1mp.ne'],
                      Real.rpow_neg_one]
            calc ⟪v x, v y⟫_ℝ ≤ p * (G.flow y / G.flow x) ^ (1 - p) := hsep_xy
              _ ≤ p * (2 * p * (d : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hpow1mp hp0.le
              _ = 1 / (2 * (d : ℝ)) := by field_simp [hp0.ne', hd_pos.ne']
          have hdiv_L : (L : ℤ) ∣ (t₂ - t₁) :=
            Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmodj, hmodi, sub_self, Int.zero_emod])
          obtain ⟨q, hq⟩ := hdiv_L
          have hq_ne : q ≠ 0 := fun h0 => by subst h0; simp at hq; exact htne (by omega)
          rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
          · have hgap : shell j + (L : ℤ) ≤ shell i := by
              have hLq : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
              omega
            rw [real_inner_comm]
            exact hsep j i hjO hiO hne_ij.symm hgap
          · have hgap : shell i + (L : ℤ) ≤ shell j := by
              have hLq : (L : ℤ) ≤ (L : ℤ) * q := by nlinarith
              omega
            exact hsep i j hiO hjO hne_ij hgap
        have hinner_ge : -1 ≤ ⟪v i, v j⟫_ℝ := by
          have hcs := abs_real_inner_le_norm (v i) (v j)
          rw [hv_norm i hiO, hv_norm j hjO, mul_one] at hcs
          exact (abs_le.mp hcs).1
        rw [hf_factor]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      -- Within each shell `B t`: mass ratio `≤ 2`, so Lemma 2(1) and 2(2) apply
      have hB_card_ub : ∀ t ∈ shells,
          ((B t).card : ℝ) ≤ (2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p))) := by
        intro t _
        let ι := {e : Rn d × Rn d // e ∈ B t}
        have hcard : Fintype.card ι = (B t).card := Fintype.card_coe (B t)
        rw [← hcard]
        have hB_sub : B t ⊆ G.outEdges O := (Finset.filter_subset _ _).trans hVa_sub
        have hbound := gaussian_halfspace_card_bound (by omega : 1 ≤ d) hp0 hp2
          (show (1 : ℝ) ≤ 2 by norm_num)
          (v := fun i : ι => v i.1)
          (hv := fun i => hv_norm i.1 (hB_sub i.2))
          (b := fun i : ι => G.flow i.1)
          (hb_pos := fun i => G.flow_pos i.1 (mem_outEdges_iff.mp (hB_sub i.2)).1)
          (hRatio := fun i j => by
            have hi := hshell_bounds i.1 (hB_sub i.2)
            have hj := hshell_bounds j.1 (hB_sub j.2)
            have hri : shell i.1 = t := (Finset.mem_filter.mp i.2).2
            have hrj : shell j.1 = t := (Finset.mem_filter.mp j.2).2
            rw [hri] at hi; rw [hrj] at hj
            have h2 : (2 : ℝ) ^ ((-t : ℤ) : ℝ) = 2 * (2 : ℝ) ^ (((-t - 1 : ℤ) : ℝ)) := by
              have hcast : ((-t - 1 : ℤ) : ℝ) = ((-t : ℤ) : ℝ) - 1 := by push_cast; rfl
              rw [hcast, Real.rpow_sub (by norm_num), Real.rpow_one]
              ring
            linarith [hi.2, hj.1])
          (hM := fun S => by
            let S' : Finset (Rn d × Rn d) := S.image Subtype.val
            have hS'_sub : S' ⊆ G.outEdges O := fun e he => by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
              exact hB_sub x.2
            have hmerge := subset_merge_out hp0 hG O S' hS'_sub
            rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h),
              Finset.sum_image (fun x _ y _ h => Subtype.ext h)] at hmerge
            exact hmerge)
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
        rw [div_self h2p_ne, one_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity)] at hbound
        have hexp : (1 / 2 : ℝ) * (1 / (1 - p)) = 1 / (2 * (1 - p)) := by field_simp [h1mp.ne']
        rw [hexp] at hbound
        exact hbound
      have hB_diag_ub : ∀ t ∈ shells,
          ∑ i ∈ B t, ∑ j ∈ B t, f ⟪v i, v j⟫_ℝ ≤
            (12 + 2 * Real.log (d : ℝ)) * ((B t).card : ℝ) ^ (2 * p) := by
        intro t _
        let ι := {e : Rn d × Rn d // e ∈ B t}
        have hcard : Fintype.card ι = (B t).card := Fintype.card_coe (B t)
        have hB_sub : B t ⊆ G.outEdges O := (Finset.filter_subset _ _).trans hVa_sub
        have hspec := spectral_frobenius_bound (by omega : 1 ≤ d) hp0 hp2
          (v := fun i : ι => v i.1)
          (hv := fun i => hv_norm i.1 (hB_sub i.2))
          (b := fun i : ι => G.flow i.1)
          (hb_pos := fun i => G.flow_pos i.1 (mem_outEdges_iff.mp (hB_sub i.2)).1)
          (hRatio := fun i j => by
            have hi := hshell_bounds i.1 (hB_sub i.2)
            have hj := hshell_bounds j.1 (hB_sub j.2)
            have hri : shell i.1 = t := (Finset.mem_filter.mp i.2).2
            have hrj : shell j.1 = t := (Finset.mem_filter.mp j.2).2
            rw [hri] at hi; rw [hrj] at hj
            have h2 : (2 : ℝ) ^ ((-t : ℤ) : ℝ) = 2 * (2 : ℝ) ^ (((-t - 1 : ℤ) : ℝ)) := by
              have hcast : ((-t - 1 : ℤ) : ℝ) = ((-t : ℤ) : ℝ) - 1 := by push_cast; rfl
              rw [hcast, Real.rpow_sub (by norm_num), Real.rpow_one]
              ring
            linarith [hi.2, hj.1])
          (hM := fun S => by
            let S' : Finset (Rn d × Rn d) := S.image Subtype.val
            have hS'_sub : S' ⊆ G.outEdges O := fun e he => by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
              exact hB_sub x.2
            have hmerge := subset_merge_out hp0 hG O S' hS'_sub
            rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h),
              Finset.sum_image (fun x _ y _ h => Subtype.ext h)] at hmerge
            exact hmerge)
        rw [hcard] at hspec
        have hsq_eq : ∑ i ∈ B t, ∑ j ∈ B t, ⟪v i, v j⟫_ℝ ^ 2 =
            ∑ i : ι, ∑ j : ι, ⟪v i.1, v j.1⟫_ℝ ^ 2 := by
          rw [← Finset.sum_attach (B t)]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_attach (B t) _).symm
        have hlin_eq : ∑ i ∈ B t, ∑ j ∈ B t, ⟪v i, v j⟫_ℝ = ‖∑ i : ι, v i.1‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          rw [← Finset.sum_attach (B t)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, ← Finset.sum_attach (B t)]
          rfl
        have hexp : ∑ i ∈ B t, ∑ j ∈ B t, f ⟪v i, v j⟫_ℝ =
            (∑ i ∈ B t, ∑ j ∈ B t, ⟪v i, v j⟫_ℝ ^ 2) +
            (1 - 1 / (2 * (d : ℝ))) * (∑ i ∈ B t, ∑ j ∈ B t, ⟪v i, v j⟫_ℝ) -
            ((B t).card : ℝ) ^ 2 / (2 * (d : ℝ)) := by
          dsimp only [f]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hexp, hsq_eq, hlin_eq]
        have h1_ge : 1 - 1 / (2 * (d : ℝ)) ≤ 1 := by
          have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
          linarith
        have hlin_le : (1 - 1 / (2 * (d : ℝ))) * ‖∑ i : ι, v i.1‖ ^ 2 ≤ ‖∑ i : ι, v i.1‖ ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) h1_ge
        have hsub_nn : 0 ≤ ((B t).card : ℝ) ^ 2 / (2 * (d : ℝ)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
        have hconst_le : 2 * Real.pi * (5 / 4 + Real.log (d : ℝ) / 4) + 4 ≤
            12 + 2 * Real.log (d : ℝ) := by nlinarith
        have hkt_nn : 0 ≤ ((B t).card : ℝ) ^ (2 * p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc (∑ i : ι, ∑ j : ι, ⟪v i.1, v j.1⟫_ℝ ^ 2) +
              (1 - 1 / (2 * (d : ℝ))) * ‖∑ i : ι, v i.1‖ ^ 2 -
              ((B t).card : ℝ) ^ 2 / (2 * (d : ℝ))
            ≤ (∑ i : ι, ∑ j : ι, ⟪v i.1, v j.1⟫_ℝ ^ 2) + ‖∑ i : ι, v i.1‖ ^ 2 := by linarith
          _ ≤ 2 * Real.pi * (5 / 4 + Real.log (d : ℝ) / 4) * ((B t).card : ℝ) ^ (2 * p) +
              4 * ((B t).card : ℝ) ^ (2 * p) := by linarith [hspec.1, hspec.2]
          _ = (2 * Real.pi * (5 / 4 + Real.log (d : ℝ) / 4) + 4) * ((B t).card : ℝ) ^ (2 * p) := by ring
          _ ≤ (12 + 2 * Real.log (d : ℝ)) * ((B t).card : ℝ) ^ (2 * p) :=
              mul_le_mul_of_nonneg_right hconst_le hkt_nn
      -- Combine upper bound across shells
      have hub : ∑ i ∈ Va, ∑ j ∈ Va, f ⟪v i, v j⟫_ℝ ≤
          (12 + 2 * Real.log (d : ℝ)) *
            ((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1) * (Va.card : ℝ) := by
        have hsplit : ∑ i ∈ Va, ∑ j ∈ Va, f ⟪v i, v j⟫_ℝ =
            ∑ t₁ ∈ shells, ∑ t₂ ∈ shells, ∑ i ∈ B t₁, ∑ j ∈ B t₂, f ⟪v i, v j⟫_ℝ := by
          conv_lhs => arg 1; rw [hVa_part]
          rw [Finset.sum_biUnion hB_disj]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          have hinner : ∀ i ∈ B t₁, ∑ j ∈ Va, f ⟪v i, v j⟫_ℝ =
              ∑ t₂ ∈ shells, ∑ j ∈ B t₂, f ⟪v i, v j⟫_ℝ := fun i _ => by
            conv_lhs => rw [hVa_part]
            exact Finset.sum_biUnion hB_disj
          rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        rw [hsplit]
        have hdrop_cross : ∑ t₁ ∈ shells, ∑ t₂ ∈ shells, ∑ i ∈ B t₁, ∑ j ∈ B t₂, f ⟪v i, v j⟫_ℝ ≤
            ∑ t ∈ shells, ∑ i ∈ B t, ∑ j ∈ B t, f ⟪v i, v j⟫_ℝ := by
          refine Finset.sum_le_sum fun t₁ ht₁ => ?_
          rw [← Finset.add_sum_erase shells _ ht₁]
          have hrest : ∑ t₂ ∈ shells.erase t₁, ∑ i ∈ B t₁, ∑ j ∈ B t₂, f ⟪v i, v j⟫_ℝ ≤ 0 :=
            Finset.sum_nonpos fun t₂ ht₂ =>
              Finset.sum_nonpos fun i hi =>
                Finset.sum_nonpos fun j hj =>
                  hcross t₁ ht₁ t₂ (Finset.mem_of_mem_erase ht₂) (Finset.ne_of_mem_erase ht₂).symm i hi j hj
          linarith
        have hsum_card : ∑ t ∈ shells, ((B t).card : ℝ) = (Va.card : ℝ) := by
          have hnat : ∑ t ∈ shells, (B t).card = Va.card := by
            conv_rhs => rw [hVa_part]
            exact (Finset.card_biUnion hB_disj).symm
          exact_mod_cast hnat
        calc ∑ t₁ ∈ shells, ∑ t₂ ∈ shells, ∑ i ∈ B t₁, ∑ j ∈ B t₂, f ⟪v i, v j⟫_ℝ
            ≤ ∑ t ∈ shells, ∑ i ∈ B t, ∑ j ∈ B t, f ⟪v i, v j⟫_ℝ := hdrop_cross
          _ ≤ ∑ t ∈ shells, (12 + 2 * Real.log (d : ℝ)) * ((B t).card : ℝ) ^ (2 * p) :=
              Finset.sum_le_sum fun t ht => hB_diag_ub t ht
          _ = (12 + 2 * Real.log (d : ℝ)) * ∑ t ∈ shells, ((B t).card : ℝ) ^ (2 * p) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (12 + 2 * Real.log (d : ℝ)) *
                ∑ t ∈ shells, (((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1) *
                  ((B t).card : ℝ)) := by
              have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by linarith)
              by_cases hkt0 : (B t).card = 0
              · rw [hkt0, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
              · have hkt_pos : (0 : ℝ) < ((B t).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkt0)
                have hsplit_pow : ((B t).card : ℝ) ^ (2 * p) =
                    ((B t).card : ℝ) ^ (2 * p - 1) * ((B t).card : ℝ) := by
                  rw [← Real.rpow_add_one hkt_pos.ne']; congr 1; ring
                rw [hsplit_pow]
                refine mul_le_mul_of_nonneg_right ?_ hkt_pos.le
                exact Real.rpow_le_rpow hkt_pos.le (hB_card_ub t ht) h2pm1.le
          _ = (12 + 2 * Real.log (d : ℝ)) *
                ((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1) * (Va.card : ℝ) := by
              rw [← Finset.mul_sum, hsum_card]; ring
      -- Cancel `Va.card > 0` and simplify powers of `2π` and `d`
      have hcomb := hlb.trans hub
      have hmul2d : (Va.card : ℝ) * (Va.card : ℝ) ≤
          (2 * (d : ℝ)) * ((12 + 2 * Real.log (d : ℝ)) *
            ((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1)) * (Va.card : ℝ) := by
        have := (div_le_iff₀ (show (0 : ℝ) < 2 * (d : ℝ) by positivity)).mp hcomb
        nlinarith
      have hcancel : (Va.card : ℝ) ≤
          (2 * (d : ℝ)) * ((12 + 2 * Real.log (d : ℝ)) *
            ((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1)) :=
        le_of_mul_le_mul_right hmul2d hKa_pos
      have hpow_simp : (2 * (d : ℝ)) * ((12 + 2 * Real.log (d : ℝ)) *
            ((2 * Real.pi * (d : ℝ)) ^ (1 / (2 * (1 - p)))) ^ (2 * p - 1)) = M_cls := by
        dsimp only [M_cls]
        rw [← Real.rpow_mul (by positivity),
          show (1 / (2 * (1 - p))) * (2 * p - 1) = (2 * p - 1) / (2 * (1 - p)) by ring,
          Real.mul_rpow (by positivity) hd_pos.le]
        have hd_comb : (d : ℝ) * (d : ℝ) ^ ((2 * p - 1) / (2 * (1 - p))) =
            (d : ℝ) ^ (1 / (2 * (1 - p))) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add hd_pos]
          congr 1; field_simp [h1mp.ne']; ring
        calc (2 * (d : ℝ)) * ((12 + 2 * Real.log (d : ℝ)) *
              ((2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ ((2 * p - 1) / (2 * (1 - p)))))
            = (24 + 4 * Real.log (d : ℝ)) * (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) *
              ((d : ℝ) * (d : ℝ) ^ ((2 * p - 1) / (2 * (1 - p)))) := by ring
          _ = (24 + 4 * Real.log (d : ℝ)) * (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) *
              (d : ℝ) ^ (1 / (2 * (1 - p))) := by rw [hd_comb]
      linarith
  -- Sum over all `L` congruence classes
  have hcard_eq : (G.outDeg O : ℝ) = ∑ a : Fin L, ((cls a).card : ℝ) := by
    unfold GSNetwork.outDeg
    have hnat : (G.outEdges O).card = ∑ a : Fin L, (cls a).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    exact_mod_cast hnat
  rw [hcard_eq]
  calc ∑ a : Fin L, ((cls a).card : ℝ) ≤ ∑ _a : Fin L, M_cls := Finset.sum_le_sum fun a _ => hcls_bound a
    _ = (L : ℝ) * M_cls := by simp
    _ = (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
          (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p))) := by
        dsimp only [M_cls, L]; ring

/-- **Theorem 1c (General Arbitrary-Mass Multi-Source Upper Bound, Eq. (3)).** -/
theorem theorem1_general_deg_bound_proof (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    let B : ℝ := 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
      (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p)))
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsLocallyOptimal G μ p → (G.deg O : ℝ) ≤ B) ∧
    BddAbove (achievedBranchingDegrees d p) ∧
    (maxBranchingDeg d p : ℝ) ≤ B := by
  dsimp only
  set B : ℝ := 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
    (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p)))
  have hpt : ∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsLocallyOptimal G μ p → (G.deg O : ℝ) ≤ B := by
    intro μ G O hG
    have hout := outDeg_general_bound d hd p hp1 hp2 μ G O hG
    have hin := outDeg_general_bound d hd p hp1 hp2 (-μ) (reverse G) O (reverse_isLocallyOptimal hG)
    rw [reverse_outDeg] at hin
    have hdeg : (G.deg O : ℝ) = (G.inDeg O : ℝ) + (G.outDeg O : ℝ) := by
      unfold GSNetwork.deg; push_cast; rfl
    dsimp only [B]
    linarith
  have hB_nn : 0 ≤ B := by
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
    have h1 : 0 ≤ 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) := by positivity
    have h2 : 0 ≤ (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) := Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ (d : ℝ) ^ (1 / (2 * (1 - p))) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hbdd : BddAbove (achievedBranchingDegrees d p) := by
    refine ⟨Nat.floor B, fun k hk => ?_⟩
    rcases hk with ⟨μ, G, O, hG, _, rfl⟩
    exact Nat.le_floor (hpt μ G O (isGlobalMinimizer_isLocallyOptimal hG))
  refine ⟨hpt, hbdd, ?_⟩
  by_cases hne : (achievedBranchingDegrees d p).Nonempty
  · have hmem : maxBranchingDeg d p ∈ achievedBranchingDegrees d p :=
      Nat.sSup_mem hne hbdd
    rcases hmem with ⟨μ, G, O, hG, _, hdeg⟩
    rw [← hdeg]
    exact hpt μ G O (isGlobalMinimizer_isLocallyOptimal hG)
  · unfold maxBranchingDeg
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa [csSup_empty] using hB_nn

end GilbertSteiner.UpperBound
