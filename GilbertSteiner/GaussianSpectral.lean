module

public import GilbertSteiner.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian Half-Space & Spectral Frobenius Bounds (Lemma 2)

Proves both parts of Lemma 2 of `scout_arxiv_gilbert_steiner.md` using Mathlib's product standard
Gaussian measure `stdGauss r := Measure.pi (fun _ : Fin r => gaussianReal 0 1)` and self-adjoint
spectral decomposition (`LinearMap.IsSymmetric.eigenvectorBasis` / `eigenvalues_antitone`):
1. **Gaussian Half-Space Bound (`gaussian_halfspace_card_bound`):**
   Using the pointwise `S_g ⊔ S_{-g}` concavity trick (`|S_g|^p + |S_{-g}|^p ≤ 2 (k/2)^p`),
   obtains the exact sharp constant `k ≤ ((α^p / 2^p) √(2π d))^{1/(1-p)}` without spherical Haar
   measure or independence of `‖g‖` and `g/‖g‖`.
2. **Spectral Frobenius Bound (`spectral_frobenius_bound`):**
   For `α = 2`, proves the uniform `ℓ₁`-projection bound `∑ |⟪v_i, u⟫| ≤ 2 k^p ‖u‖`,
   `‖∑ v_i‖² ≤ 4 k^{2p}`, and `∑_{i, j} ⟪v_i, v_j⟫² ≤ 2π (5/4 + (1/4) ln d) k^{2p}` via Gaussian
   rank-`r` projections, Abel majorization, and the harmonic-sum bound.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace GilbertSteiner.GaussianSpectral

open GilbertSteiner

/-! ### 1. Standard Product Gaussian `N(0, I_r)` & Exact Moments -/

/-- Product standard Gaussian probability measure `N(0, I_r)` on `Fin r → ℝ`. -/
private noncomputable def stdGauss (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ : Fin r => gaussianReal 0 1

private instance instIsProbabilityMeasureStdGauss (r : ℕ) : IsProbabilityMeasure (stdGauss r) := by
  unfold stdGauss; infer_instance

/-- First absolute moment of `N(0, v)`: `∫ |x| dN(0, v) = √(2v / π)`. -/
private lemma integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 v) = Real.sqrt (2 * (v : ℝ) / Real.pi) := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
    have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi * ↑v))⁻¹ * Real.exp (-x ^ 2 / (2 * ↑v)) * |x|) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi * ↑v))⁻¹ * (|x| * Real.exp (-x ^ 2 / (2 * ↑v))) := by
      ext x; ring
    rw [heq, integral_const_mul]
    -- Compute `∫ x in Ioi 0, x * exp (-x^2 / (2v)) = v` by FTC
    have hint_on : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / (2 * ↑v))) (Set.Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹) (by positivity)
        (s := 1) (by norm_num)
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one]
      congr 2; ring
    have hint_Ioi : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / (2 * ↑v)) = (v : ℝ) := by
      let F : ℝ → ℝ := fun x => -(v : ℝ) * Real.exp (-x ^ 2 / (2 * ↑v))
      have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (x * Real.exp (-x ^ 2 / (2 * ↑v))) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
          have hp := (hasDerivAt_pow 2 x).neg.div_const (2 * (v : ℝ))
          convert hp using 1; field_simp [hv_pos.ne']; ring
        have h2 := (h1.exp).const_mul (-(v : ℝ))
        convert h2 using 1; field_simp [hv_pos.ne']
      have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
        have hc : Continuous F := by fun_prop
        exact hc.continuousWithinAt
      have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
        have harg : Filter.Tendsto (fun x : ℝ => -x ^ 2 / (2 * (v : ℝ))) Filter.atTop Filter.atBot := by
          have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_pow_atTop (by norm_num)
          have hneg : Filter.Tendsto (fun x : ℝ => -(x ^ 2)) Filter.atTop Filter.atBot :=
            Filter.tendsto_neg_atTop_atBot.comp hsq
          exact Filter.Tendsto.atBot_div_const (show (0 : ℝ) < 2 * (v : ℝ) by positivity) hneg
        have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / (2 * (v : ℝ)))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp harg
        simpa [F] using hexp.const_mul (-(v : ℝ))
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_on htend
      simp only [F, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
        zero_sub, neg_neg] at hftc
      exact hftc
    -- Use evenness to get `∫ ℝ, |x| * exp(-x^2 / (2v)) = 2 * v`
    have hInt_all : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / (2 * ↑v))) := by
      have h := (integrable_rpow_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹) (by positivity)
        (s := 1) (by norm_num)).abs
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Real.rpow_one, abs_mul, abs_of_pos (Real.exp_pos _)]
      congr 2; ring
    have hint_all : ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / (2 * ↑v)) = 2 * (v : ℝ) := by
      have hunion : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
      have hsplit : ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / (2 * ↑v)) =
          (∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v))) +
          (∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v))) := by
        rw [← setIntegral_univ, ← hunion,
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hInt_all.integrableOn hInt_all.integrableOn]
      have hpos_eq : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v)) = (v : ℝ) := by
        calc ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v))
            = ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / (2 * ↑v)) :=
              setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
          _ = (v : ℝ) := hint_Ioi
      have hneg_eq : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v)) = (v : ℝ) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
          ext x; simp
        calc ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / (2 * ↑v))
            = ∫ x in (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ),
                |(-x)| * Real.exp (-(-x) ^ 2 / (2 * ↑v)) := by
              rw [hpre]
              refine setIntegral_congr_fun measurableSet_Iic fun x _ => by simp
          _ = ∫ y in Set.Ici (0 : ℝ), |y| * Real.exp (-y ^ 2 / (2 * ↑v)) :=
              hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
                (fun y : ℝ => |y| * Real.exp (-y ^ 2 / (2 * ↑v))) (Set.Ici 0)
          _ = (v : ℝ) := by rw [integral_Ici_eq_integral_Ioi, hpos_eq]
      rw [hsplit, hneg_eq, hpos_eq]; ring
    rw [hint_all]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqv : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv_pos.le
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqv_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    field_simp [hsqpi, hsq2_ne, hsqv_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hv_pos.le]

/-- Linear combination of i.i.d. standard Gaussians on a finite subset `s ⊆ Fin r` has law
`N(0, ∑_{a ∈ s} c_a^2)`. -/
private lemma hasLaw_finset_sum_stdGauss (r : ℕ) (c : Fin r → ℝ) (s : Finset (Fin r)) :
    HasLaw (fun z : Fin r → ℝ => ∑ a ∈ s, c a * z a)
      (gaussianReal 0 (NNReal.mk (∑ a ∈ s, (c a) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      (stdGauss r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : NNReal.mk (∑ a ∈ (∅ : Finset (Fin r)), (c a) ^ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) = 0 := by
      ext; simp
    rw [h0, gaussianReal_zero_var]
    simp only [Finset.sum_empty]
    exact ⟨aemeasurable_const, (Measure.map_const (stdGauss r) (0 : ℝ)).trans (by simp)⟩
  | @insert a s ha ih =>
    have hcoord : HasLaw (fun z : Fin r → ℝ => z a) (gaussianReal 0 1) (stdGauss r) :=
      ⟨(measurable_pi_apply a).aemeasurable,
        (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) a).map_eq⟩
    have ha_law : HasLaw (fun z : Fin r → ℝ => c a * z a)
        (gaussianReal 0 (NNReal.mk ((c a) ^ 2) (sq_nonneg _))) (stdGauss r) := by
      have h := gaussianReal_const_mul hcoord (c a)
      simpa using h
    have hi : iIndepFun (fun i (z : Fin r → ℝ) => c i * z i) (stdGauss r) :=
      iIndepFun_pi (X := fun i x => c i * x) (fun i => by fun_prop)
    have hind : IndepFun (∑ i ∈ s, fun z : Fin r → ℝ => c i * z i)
        (fun z : Fin r → ℝ => c a * z a) (stdGauss r) :=
      hi.indepFun_finsetSum_of_notMem (fun i => by fun_prop) ha
    have hih' : HasLaw (∑ i ∈ s, fun z : Fin r → ℝ => c i * z i)
        (gaussianReal 0 (NNReal.mk (∑ i ∈ s, (c i) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
        (stdGauss r) := by
      convert ih using 1
      ext z; simp [Finset.sum_apply]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind.symm ha_law hih'
    have hmeas : AEMeasurable (fun z : Fin r → ℝ => ∑ i ∈ insert a s, c i * z i) (stdGauss r) :=
      (Finset.measurable_sum (insert a s) fun i _ => measurable_const.mul (measurable_pi_apply i)).aemeasurable
    refine ⟨hmeas, ?_⟩
    have hfun : (fun z : Fin r → ℝ => ∑ i ∈ insert a s, c i * z i) =
        (fun z : Fin r → ℝ => c a * z a) + (∑ i ∈ s, fun z : Fin r → ℝ => c i * z i) := by
      ext z; simp [Finset.sum_insert ha, Finset.sum_apply]
    rw [hfun, hadd]
    congr 1
    · ring
    · ext; simp [Finset.sum_insert ha]

/-- Exact law of any linear combination `∑ a, c a * z a` under `stdGauss r`. -/
private lemma hasLaw_linear_comb_stdGauss (r : ℕ) (c : Fin r → ℝ) :
    HasLaw (fun z : Fin r → ℝ => ∑ a : Fin r, c a * z a)
      (gaussianReal 0 (NNReal.mk (∑ a : Fin r, (c a) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      (stdGauss r) :=
  hasLaw_finset_sum_stdGauss r c Finset.univ

/-- Exact expectation `E[|∑ a, c a * z a|] = √(2/π) * √(∑ a, c_a^2)` under `stdGauss r`. -/
private lemma integral_abs_linear_comb_stdGauss (r : ℕ) (c : Fin r → ℝ) :
    ∫ z : Fin r → ℝ, |∑ a : Fin r, c a * z a| ∂(stdGauss r) =
      Real.sqrt (2 / Real.pi) * Real.sqrt (∑ a : Fin r, (c a) ^ 2) := by
  have hlaw := hasLaw_linear_comb_stdGauss r c
  have hmap : ∫ z : Fin r → ℝ, |∑ a : Fin r, c a * z a| ∂(stdGauss r) =
      ∫ x : ℝ, |x| ∂((stdGauss r).map (fun z : Fin r → ℝ => ∑ a : Fin r, c a * z a)) :=
    (integral_map hlaw.aemeasurable (by fun_prop)).symm
  rw [hmap, hlaw.map_eq, integral_abs_gaussianReal]
  simp only [NNReal.coe_mk]
  have hsum_nn : 0 ≤ ∑ a : Fin r, (c a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [show 2 * (∑ a : Fin r, (c a) ^ 2) / Real.pi = (2 / Real.pi) * (∑ a : Fin r, (c a) ^ 2) by ring,
    Real.sqrt_mul (by positivity)]

/-- Integrability of `|∑ a, c a * z a|` under `stdGauss r`. -/
private lemma integrable_abs_linear_comb_stdGauss (r : ℕ) (c : Fin r → ℝ) :
    Integrable (fun z : Fin r → ℝ => |∑ a : Fin r, c a * z a|) (stdGauss r) := by
  have hlaw := hasLaw_linear_comb_stdGauss r c
  have hmem : Integrable (fun x : ℝ => |x|) ((stdGauss r).map (fun z => ∑ a : Fin r, c a * z a)) := by
    rw [hlaw.map_eq]
    exact (memLp_id_gaussianReal 1).integrable le_rfl |>.abs
  exact (integrable_map_measure hmem.aestronglyMeasurable hlaw.aemeasurable).mp hmem

/-- Integrability of `(z a) ^ 2` and `∫ (z a)^2 = 1` under `stdGauss r`. -/
private lemma integrable_sq_coord_stdGauss (r : ℕ) (a : Fin r) :
    Integrable (fun z : Fin r → ℝ => (z a) ^ 2) (stdGauss r) ∧
    ∫ z : Fin r → ℝ, (z a) ^ 2 ∂(stdGauss r) = 1 := by
  have hmp : MeasurePreserving (fun z : Fin r → ℝ => z a) (stdGauss r) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) a
  have hmem2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint : Integrable (fun z : Fin r → ℝ => (z a) ^ 2) (stdGauss r) :=
    hmp.integrable_comp_of_integrable hmem2
  have hval : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  refine ⟨hint, ?_⟩
  rw [← hval, ← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable (by fun_prop)]

/-- Integrability of `√(∑ a, (z a)^2)` and `E[√(∑ a, (z a)^2)] ≤ √r` under `stdGauss r`. -/
private lemma integral_sqrt_sum_sq_stdGauss_le (r : ℕ) :
    Integrable (fun z : Fin r → ℝ => Real.sqrt (∑ a : Fin r, (z a) ^ 2)) (stdGauss r) ∧
    ∫ z : Fin r → ℝ, Real.sqrt (∑ a : Fin r, (z a) ^ 2) ∂(stdGauss r) ≤ Real.sqrt (r : ℝ) := by
  let f : (Fin r → ℝ) → ℝ := fun z => Real.sqrt (∑ a : Fin r, (z a) ^ 2)
  have hf_nn : ∀ z, 0 ≤ f z := fun z => Real.sqrt_nonneg _
  have hf_sq : ∀ z, (f z) ^ 2 = ∑ a : Fin r, (z a) ^ 2 := fun z =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf2_int : Integrable (fun z => (f z) ^ 2) (stdGauss r) := by
    simp_rw [hf_sq]
    exact integrable_finsetSum Finset.univ fun a _ => (integrable_sq_coord_stdGauss r a).1
  have hf2_val : ∫ z, (f z) ^ 2 ∂(stdGauss r) = (r : ℝ) := by
    simp_rw [hf_sq]
    rw [integral_finsetSum Finset.univ fun a _ => (integrable_sq_coord_stdGauss r a).1]
    simp [fun a => (integrable_sq_coord_stdGauss r a).2]
  have hf_int : Integrable f (stdGauss r) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf2_int) (by fun_prop) ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hf_nn z)]
    nlinarith [sq_nonneg (f z - 1)]
  refine ⟨hf_int, ?_⟩
  set c : ℝ := ∫ z, f z ∂(stdGauss r)
  have hc_nn : 0 ≤ c := integral_nonneg hf_nn
  have hvar_nn : 0 ≤ ∫ z, (f z - c) ^ 2 ∂(stdGauss r) := integral_nonneg fun z => sq_nonneg _
  have hexp : (fun z => (f z - c) ^ 2) = fun z => (f z) ^ 2 - 2 * c * f z + c ^ 2 := by
    ext z; ring
  have hvar_eq : ∫ z, (f z - c) ^ 2 ∂(stdGauss r) = (r : ℝ) - c ^ 2 := by
    have hsub_int : Integrable (fun z => (f z) ^ 2 - 2 * c * f z) (stdGauss r) :=
      hf2_int.sub (hf_int.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * c)), integral_const_mul, hf2_val,
      integral_const, probReal_univ, one_smul]
    dsimp only [c]; ring
  have hcsq : c ^ 2 ≤ (r : ℝ) := by linarith
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc_nn).symm
    _ ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt hcsq

/-! ### 2. Pointwise `S_g ⊔ S_{-g}` Concavity Bound & Lemma 2(1) -/

/-- Concavity inequality `a^p + b^p ≤ 2 * ((k / 2) ^ p)` for `0 ≤ a, b`, `a + b ≤ k`, `0 < p < 1`. -/
private lemma rpow_add_rpow_le_two_mul_half {p a b k : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ k) :
    a ^ p + b ^ p ≤ 2 * (k / 2) ^ p := by
  have hconc := (Real.concaveOn_rpow hp0.le hp1.le).2 ha hb
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hmid] at hconc
  have hmono : ((a + b) / 2) ^ p ≤ (k / 2) ^ p :=
    Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
  linarith

/-- Pointwise `ℓ₁`-projection bound from subset-merge condition:
for any `u : Rn d`, `∑ i, (b i)^p |⟪v i, u⟫| ≤ (α b_min)^p * 2 * (k/2)^p * ‖u‖`. -/
private lemma pointwise_weighted_l1_bound {d : ℕ} {ι : Type*} [Fintype ι]
    {p α bmin : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 1 ≤ α) (hbmin : 0 < bmin)
    {v : ι → Rn d} {b : ι → ℝ}
    (hb_hi : ∀ i, b i ≤ α * bmin) (hb_pos : ∀ i, 0 < b i)
    (hM : ∀ S : Finset ι, ‖∑ i ∈ S, (b i) ^ p • v i‖ ≤ (∑ i ∈ S, b i) ^ p)
    (u : Rn d) :
    ∑ i : ι, (b i) ^ p * |⟪v i, u⟫_ℝ| ≤
      (α * bmin) ^ p * (2 * ((Fintype.card ι : ℝ) / 2) ^ p) * ‖u‖ := by
  classical
  let Spos : Finset ι := Finset.univ.filter fun i => 0 < ⟪v i, u⟫_ℝ
  let Sneg : Finset ι := Finset.univ.filter fun i => ⟪v i, u⟫_ℝ < 0
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2
    linarith
  have hcard_le : Spos.card + Sneg.card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsplit : ∑ i : ι, (b i) ^ p * |⟪v i, u⟫_ℝ| =
      ⟪∑ i ∈ Spos, (b i) ^ p • v i, u⟫_ℝ + ⟪∑ i ∈ Sneg, (b i) ^ p • v i, -u⟫_ℝ := by
    rw [sum_inner, sum_inner]
    simp_rw [real_inner_smul_left, inner_neg_right]
    have h1 : ∑ i ∈ Spos, (b i) ^ p * ⟪v i, u⟫_ℝ =
        ∑ i : ι, if 0 < ⟪v i, u⟫_ℝ then (b i) ^ p * |⟪v i, u⟫_ℝ| else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [abs_of_pos h]
      · rfl
    have h2 : ∑ i ∈ Sneg, (b i) ^ p * -⟪v i, u⟫_ℝ =
        ∑ i : ι, if ⟪v i, u⟫_ℝ < 0 then (b i) ^ p * |⟪v i, u⟫_ℝ| else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [abs_of_neg h]
      · rfl
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy ⟪v i, u⟫_ℝ 0 with hlt | heq | hgt
    · simp [not_lt.mpr hlt.le, hlt]
    · simp [heq]
    · simp [hgt, not_lt.mpr hgt.le]
  have hbound : ∀ S : Finset ι, (∑ i ∈ S, b i) ^ p ≤ (α * bmin) ^ p * (S.card : ℝ) ^ p := by
    intro S
    have hsum : ∑ i ∈ S, b i ≤ (α * bmin) * (S.card : ℝ) := by
      calc ∑ i ∈ S, b i ≤ ∑ _i ∈ S, (α * bmin) := Finset.sum_le_sum fun i _ => hb_hi i
        _ = (S.card : ℝ) * (α * bmin) := by simp
        _ = (α * bmin) * (S.card : ℝ) := by ring
    calc (∑ i ∈ S, b i) ^ p ≤ ((α * bmin) * (S.card : ℝ)) ^ p :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => (hb_pos i).le) hsum hp0.le
      _ = (α * bmin) ^ p * (S.card : ℝ) ^ p :=
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  have hcs1 : ⟪∑ i ∈ Spos, (b i) ^ p • v i, u⟫_ℝ ≤ (α * bmin) ^ p * (Spos.card : ℝ) ^ p * ‖u‖ := by
    calc ⟪∑ i ∈ Spos, (b i) ^ p • v i, u⟫_ℝ
        ≤ ‖∑ i ∈ Spos, (b i) ^ p • v i‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (∑ i ∈ Spos, b i) ^ p * ‖u‖ := mul_le_mul_of_nonneg_right (hM Spos) (norm_nonneg _)
      _ ≤ (α * bmin) ^ p * (Spos.card : ℝ) ^ p * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hbound Spos) (norm_nonneg _)
  have hcs2 : ⟪∑ i ∈ Sneg, (b i) ^ p • v i, -u⟫_ℝ ≤ (α * bmin) ^ p * (Sneg.card : ℝ) ^ p * ‖u‖ := by
    calc ⟪∑ i ∈ Sneg, (b i) ^ p • v i, -u⟫_ℝ
        ≤ ‖∑ i ∈ Sneg, (b i) ^ p • v i‖ * ‖-u‖ := real_inner_le_norm _ _
      _ = ‖∑ i ∈ Sneg, (b i) ^ p • v i‖ * ‖u‖ := by rw [norm_neg]
      _ ≤ (∑ i ∈ Sneg, b i) ^ p * ‖u‖ := mul_le_mul_of_nonneg_right (hM Sneg) (norm_nonneg _)
      _ ≤ (α * bmin) ^ p * (Sneg.card : ℝ) ^ p * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hbound Sneg) (norm_nonneg _)
  have hcard_leR : (Spos.card : ℝ) + (Sneg.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_le
  have hconc := rpow_add_rpow_le_two_mul_half hp0 hp1 (Nat.cast_nonneg Spos.card)
    (Nat.cast_nonneg Sneg.card) hcard_leR
  have hfac : 0 ≤ (α * bmin) ^ p * ‖u‖ := mul_nonneg (Real.rpow_nonneg (by positivity) p) (norm_nonneg u)
  calc ∑ i : ι, (b i) ^ p * |⟪v i, u⟫_ℝ|
      = ⟪∑ i ∈ Spos, (b i) ^ p • v i, u⟫_ℝ + ⟪∑ i ∈ Sneg, (b i) ^ p • v i, -u⟫_ℝ := hsplit
    _ ≤ (α * bmin) ^ p * ((Spos.card : ℝ) ^ p + (Sneg.card : ℝ) ^ p) * ‖u‖ := by linarith
    _ ≤ (α * bmin) ^ p * (2 * ((Fintype.card ι : ℝ) / 2) ^ p) * ‖u‖ := by
        have := mul_le_mul_of_nonneg_left hconc hfac
        linarith

/-- **Lemma 2(1) (Gaussian Half-Space Cardinality Bound, Eq. (8)):**
For any finite family of unit vectors `v : ι → Rn d` (`d ≥ 1`) with positive masses `b : ι → ℝ`
having ratio `≤ α` (`α ≥ 1`) and satisfying the subset-merge inequality `(M-out)`,
`k ≤ ((α^p / 2^p) * √(2π d))^{1/(1-p)}`. -/
theorem gaussian_halfspace_card_bound {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 1 ≤ α)
    {v : ι → Rn d} (hv : ∀ i, ‖v i‖ = 1)
    {b : ι → ℝ} (hb_pos : ∀ i, 0 < b i) (hRatio : ∀ i j, b i ≤ α * b j)
    (hM : ∀ S : Finset ι, ‖∑ i ∈ S, (b i) ^ p • v i‖ ≤ (∑ i ∈ S, b i) ^ p) :
    (Fintype.card ι : ℝ) ≤
      (α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ))) ^ (1 / (1 - p)) := by
  by_cases hne : Nonempty ι
  · classical
    have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    set bmin : ℝ := Finset.univ.inf' huniv b
    have hbmin_pos : 0 < bmin := by
      dsimp only [bmin]; rw [Finset.lt_inf'_iff]; exact fun i _ => hb_pos i
    have hb_lo : ∀ i, bmin ≤ b i := fun i => Finset.inf'_le b (Finset.mem_univ i)
    have hb_hi : ∀ i, b i ≤ α * bmin := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' huniv b
      intro i; dsimp only [bmin]; rw [hj₀]; exact hRatio i j₀
    set k : ℝ := (Fintype.card ι : ℝ)
    have hk_pos : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos)
    -- Pointwise inequality for `z : Fin d → ℝ`
    have hpt : ∀ z : Fin d → ℝ,
        ∑ i : ι, (b i) ^ p * |∑ a : Fin d, (v i).ofLp a * z a| ≤
        (α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (∑ a : Fin d, (z a) ^ 2) := by
      intro z
      let u : Rn d := WithLp.toLp 2 z
      have hu_norm : ‖u‖ = Real.sqrt (∑ a : Fin d, (z a) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1; refine Finset.sum_congr rfl fun a _ => by simp [u]
      have hinner : ∀ i, ⟪v i, u⟫_ℝ = ∑ a : Fin d, (v i).ofLp a * z a := by
        intro i
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ => by simp [u, mul_comm]
      have hpw := pointwise_weighted_l1_bound hp0 hp1 hα hbmin_pos hb_hi hb_pos hM u
      simpa only [hinner, hu_norm, k] using hpw
    -- Integrate both sides over `stdGauss d`
    have hint_lhs : Integrable (fun z : Fin d → ℝ =>
        ∑ i : ι, (b i) ^ p * |∑ a : Fin d, (v i).ofLp a * z a|) (stdGauss d) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (integrable_abs_linear_comb_stdGauss d (fun a => (v i).ofLp a)).const_mul ((b i) ^ p)
    have hrhs_int_and_le := integral_sqrt_sum_sq_stdGauss_le d
    have hint_rhs : Integrable (fun z : Fin d → ℝ =>
        (α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (∑ a : Fin d, (z a) ^ 2)) (stdGauss d) :=
      hrhs_int_and_le.1.const_mul _
    have hint_le : ∫ z, (∑ i : ι, (b i) ^ p * |∑ a : Fin d, (v i).ofLp a * z a|) ∂(stdGauss d) ≤
        ∫ z, ((α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (∑ a : Fin d, (z a) ^ 2)) ∂(stdGauss d) :=
      integral_mono hint_lhs hint_rhs hpt
    -- Evaluate LHS integral
    have hlhs_eq : ∫ z, (∑ i : ι, (b i) ^ p * |∑ a : Fin d, (v i).ofLp a * z a|) ∂(stdGauss d) =
        Real.sqrt (2 / Real.pi) * ∑ i : ι, (b i) ^ p := by
      rw [integral_finsetSum Finset.univ fun i _ =>
        (integrable_abs_linear_comb_stdGauss d (fun a => (v i).ofLp a)).const_mul ((b i) ^ p)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_abs_linear_comb_stdGauss]
      have hvn : Real.sqrt (∑ a : Fin d, ((v i).ofLp a) ^ 2) = 1 := by
        have h := hv i
        rw [EuclideanSpace.norm_eq] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hvn, mul_one]; ring
    have hlhs_lb : Real.sqrt (2 / Real.pi) * (k * bmin ^ p) ≤
        Real.sqrt (2 / Real.pi) * ∑ i : ι, (b i) ^ p := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc k * bmin ^ p = ∑ _i : ι, bmin ^ p := by simp [k]
        _ ≤ ∑ i : ι, (b i) ^ p :=
          Finset.sum_le_sum fun i _ => Real.rpow_le_rpow hbmin_pos.le (hb_lo i) hp0.le
    -- Evaluate RHS upper bound
    have hrhs_ub : ∫ z, ((α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (∑ a : Fin d, (z a) ^ 2)) ∂(stdGauss d) ≤
        (α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (d : ℝ) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hrhs_int_and_le.2 (by positivity)
    -- Combine and solve for `k`
    have hcomb : Real.sqrt (2 / Real.pi) * (k * bmin ^ p) ≤
        (α * bmin) ^ p * (2 * (k / 2) ^ p) * Real.sqrt (d : ℝ) := by linarith
    have hbp_pos : 0 < bmin ^ p := Real.rpow_pos_of_pos hbmin_pos p
    have hαb : (α * bmin) ^ p = α ^ p * bmin ^ p := Real.mul_rpow (by linarith) hbmin_pos.le
    have hk2 : (k / 2) ^ p = k ^ p / (2 : ℝ) ^ p := Real.div_rpow hk_pos.le (by norm_num) p
    rw [hαb, hk2] at hcomb
    have hcancel : Real.sqrt (2 / Real.pi) * k ≤ α ^ p * (2 * (k ^ p / (2 : ℝ) ^ p)) * Real.sqrt (d : ℝ) := by
      have : Real.sqrt (2 / Real.pi) * k * bmin ^ p ≤
          α ^ p * (2 * (k ^ p / (2 : ℝ) ^ p)) * Real.sqrt (d : ℝ) * bmin ^ p := by linarith
      exact le_of_mul_le_mul_right this hbp_pos
    have hkp_pos : 0 < k ^ p := Real.rpow_pos_of_pos hk_pos p
    have h1mp_pos : 0 < 1 - p := by linarith
    have hk_pow : k ^ (1 - p) ≤ α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ)) := by
      have hsq_id : Real.sqrt (2 * Real.pi * (d : ℝ)) =
          2 / Real.sqrt (2 / Real.pi) * Real.sqrt (d : ℝ) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_div (by norm_num)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        field_simp [hsq2_ne, hsqpi_ne]
        nlinarith [hsq2]
      rw [hsq_id]
      have hsq_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hdiv : k / k ^ p ≤ α ^ p / (2 : ℝ) ^ p * (2 / Real.sqrt (2 / Real.pi) * Real.sqrt (d : ℝ)) := by
        rw [div_le_iff₀ hkp_pos]
        have h1 : Real.sqrt (2 / Real.pi) * k ≤
            Real.sqrt (2 / Real.pi) * (α ^ p / (2 : ℝ) ^ p * (2 / Real.sqrt (2 / Real.pi) * Real.sqrt (d : ℝ)) * k ^ p) := by
          have hsimp : Real.sqrt (2 / Real.pi) * (α ^ p / (2 : ℝ) ^ p * (2 / Real.sqrt (2 / Real.pi) * Real.sqrt (d : ℝ)) * k ^ p) =
              α ^ p * (2 * (k ^ p / (2 : ℝ) ^ p)) * Real.sqrt (d : ℝ) := by
            field_simp [hsq_pos.ne']
          rw [hsimp]
          exact hcancel
        exact le_of_mul_le_mul_left h1 hsq_pos
      have hk_rpow : k ^ (1 - p) = k / k ^ p := by
        rw [Real.rpow_sub hk_pos, Real.rpow_one]
      rw [hk_rpow]
      exact hdiv
    -- Raise both sides to `1 / (1 - p) > 0`
    have hinv_pos : 0 < 1 / (1 - p) := div_pos zero_lt_one h1mp_pos
    calc k = (k ^ (1 - p)) ^ (1 / (1 - p)) := by
          rw [← Real.rpow_mul hk_pos.le, mul_one_div_cancel h1mp_pos.ne', Real.rpow_one]
      _ ≤ (α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ))) ^ (1 / (1 - p)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) hk_pow hinv_pos.le
  · have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [h0, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _

/-! ### 3. Abel Majorization, Harmonic Bound, and Lemma 2(2) -/

/-- Uniform `ℓ₁`-projection bound for mass ratio `α = 2`:
`∑ i, |⟪v i, u⟫| ≤ 2 * k^p * ‖u‖` for all `u : Rn d`. -/
lemma l1_proj_bound_ratio_two {d : ℕ} {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ι → Rn d} {b : ι → ℝ} (hb_pos : ∀ i, 0 < b i) (hRatio : ∀ i j, b i ≤ 2 * b j)
    (hM : ∀ S : Finset ι, ‖∑ i ∈ S, (b i) ^ p • v i‖ ≤ (∑ i ∈ S, b i) ^ p)
    (u : Rn d) :
    ∑ i : ι, |⟪v i, u⟫_ℝ| ≤ 2 * (Fintype.card ι : ℝ) ^ p * ‖u‖ := by
  by_cases hne : Nonempty ι
  · classical
    have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    set bmin : ℝ := Finset.univ.inf' huniv b
    have hbmin_pos : 0 < bmin := by
      dsimp only [bmin]; rw [Finset.lt_inf'_iff]; exact fun i _ => hb_pos i
    have hb_lo : ∀ i, bmin ≤ b i := fun i => Finset.inf'_le b (Finset.mem_univ i)
    have hb_hi : ∀ i, b i ≤ 2 * bmin := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' huniv b
      intro i; dsimp only [bmin]; rw [hj₀]; exact hRatio i j₀
    have hpw := pointwise_weighted_l1_bound hp0 hp1 (show (1 : ℝ) ≤ 2 by norm_num)
      hbmin_pos hb_hi hb_pos hM u
    have hbp_pos : 0 < bmin ^ p := Real.rpow_pos_of_pos hbmin_pos p
    have hlhs : bmin ^ p * ∑ i : ι, |⟪v i, u⟫_ℝ| ≤ ∑ i : ι, (b i) ^ p * |⟪v i, u⟫_ℝ| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbmin_pos.le (hb_lo i) hp0.le) (abs_nonneg _)
    have hrhs_eq : (2 * bmin) ^ p * (2 * ((Fintype.card ι : ℝ) / 2) ^ p) * ‖u‖ =
        bmin ^ p * (2 * (Fintype.card ι : ℝ) ^ p * ‖u‖) := by
      rw [Real.mul_rpow (by norm_num) hbmin_pos.le,
        Real.div_rpow (Nat.cast_nonneg _) (by norm_num)]
      have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      field_simp [h2p]
    rw [hrhs_eq] at hpw
    exact le_of_mul_le_mul_left (hlhs.trans hpw) hbp_pos
  · have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    have hsum : ∑ i : ι, |⟪v i, u⟫_ℝ| = 0 := by
      have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
    rw [hsum, h0, Nat.cast_zero, Real.zero_rpow hp0.ne', mul_zero, zero_mul]

/-- Abel summation majorization: if `lam : Fin d → ℝ` is antitone, nonnegative, and
`∑_{j < r} lam j ≤ ∑_{j < r} mu j` for all `r ≤ d`, then `∑_j lam_j^2 ≤ ∑_j mu_j^2`. -/
private lemma abel_majorization_sq (d : ℕ) (lam mu : Fin d → ℝ)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_anti : Antitone lam)
    (hpref : ∀ r : ℕ, r ≤ d →
      ∑ j : Fin d with j.1 < r, lam j ≤ ∑ j : Fin d with j.1 < r, mu j) :
    ∑ j : Fin d, (lam j) ^ 2 ≤ ∑ j : Fin d, (mu j) ^ 2 := by
  classical
  -- Prove `0 ≤ ∑_j (mu_j - lam_j) * lam_j` by Abel summation on `D r = ∑_{j < r} (mu_j - lam_j) ≥ 0`
  let D : ℕ → ℝ := fun r => ∑ j : Fin d with j.1 < r, (mu j - lam j)
  have hD_nn : ∀ r ≤ d, 0 ≤ D r := fun r hr => by
    dsimp only [D]; rw [Finset.sum_sub_distrib]; linarith [hpref r hr]
  have hD0 : D 0 = 0 := by simp [D]
  have hD_step : ∀ j : Fin d, D (j.1 + 1) - D j.1 = mu j - lam j := by
    intro j
    have hfilt : (Finset.univ.filter fun i : Fin d => i.1 < j.1 + 1) =
        insert j (Finset.univ.filter fun i : Fin d => i.1 < j.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases heq : i.1 = j.1
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | hi) <;> omega
    have hnot : j ∉ (Finset.univ.filter fun i : Fin d => i.1 < j.1) := by simp
    dsimp only [D]
    rw [hfilt, Finset.sum_insert hnot]
    ring
  -- Show `∑_{j < r} lam j * (D (j + 1) - D j) ≥ lam (r - 1) * D r` by induction on `r ≤ d`
  have habel : ∀ r (hr : r ≤ d),
      (if h : 0 < r then lam ⟨r - 1, by omega⟩ * D r else 0) ≤
      ∑ j : Fin d with j.1 < r, lam j * (mu j - lam j) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let jm : Fin d := ⟨m, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin d => i.1 < m + 1) =
          insert jm (Finset.univ.filter fun i : Fin d => i.1 < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases heq : i.1 = m
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> simp [jm]; omega
      have hnot : jm ∉ (Finset.univ.filter fun i : Fin d => i.1 < m) := by simp [jm]
      rw [hfilt, Finset.sum_insert hnot, ← hD_step jm]
      have hpos : 0 < m + 1 := Nat.succ_pos m
      simp only [hpos, dite_true]
      have hjm_eq : (⟨m + 1 - 1, by omega⟩ : Fin d) = jm := Fin.ext (by simp [jm])
      rw [hjm_eq]
      have hih := ih (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        simp only [lt_irrefl, dite_false] at hih
        have hD0' : D jm.1 = 0 := by simp [jm, hD0]
        have hD1' : D (jm.1 + 1) = D 1 := rfl
        rw [hD0', sub_zero, hD1']
        linarith
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        simp only [hm_pos, dite_true] at hih
        have hanti : lam jm ≤ lam ⟨m - 1, by omega⟩ :=
          hlam_anti (show (⟨m - 1, by omega⟩ : Fin d) ≤ jm by change m - 1 ≤ m; omega)
        have hDm_nn : 0 ≤ D m := hD_nn m (by omega)
        have hdiff_nn : 0 ≤ (lam ⟨m - 1, by omega⟩ - lam jm) * D m :=
          mul_nonneg (by linarith) hDm_nn
        have hjm1 : jm.1 = m := rfl
        rw [hjm1]
        linarith
  have hnonneg : 0 ≤ ∑ j : Fin d, lam j * (mu j - lam j) := by
    have hfull : (Finset.univ.filter fun j : Fin d => j.1 < d) = Finset.univ := by
      ext j; simp
    have hab := habel d le_rfl
    rw [hfull] at hab
    by_cases hd0 : 0 < d
    · simp only [hd0, dite_true] at hab
      have := mul_nonneg (hlam_nn ⟨d - 1, by omega⟩) (hD_nn d le_rfl)
      linarith
    · simp only [hd0, dite_false] at hab
      exact hab
  have hsq_diff : ∑ j : Fin d, ((mu j) ^ 2 - (lam j) ^ 2) =
      ∑ j : Fin d, (2 * (lam j * (mu j - lam j)) + (mu j - lam j) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, hsq_diff, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_nn : 0 ≤ ∑ j : Fin d, (mu j - lam j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Elementary harmonic bound: `∑_{m ∈ Finset.Ico 1 d} (m : ℝ)⁻¹ ≤ 1 + Real.log d` for `d ≥ 1`. -/
private lemma harmonic_le_one_add_log (d : ℕ) (hd : 1 ≤ d) :
    ∑ m ∈ Finset.Ico 1 d, ((m : ℝ))⁻¹ ≤ 1 + Real.log (d : ℝ) := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      by_cases hn2 : n = 1
      · subst hn2
        have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hico : Finset.Ico 1 2 = {1} := by decide
        rw [hico, Finset.sum_singleton]
        norm_num; linarith
      · have hn2' : 2 ≤ n := by omega
        have hstep : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : n ∉ Finset.Ico 1 n := by simp
        rw [hstep, Finset.sum_insert hnot]
        have hih := ih hn1
        -- `1 / n ≤ log (n / (n - 1))`? Better: `1 / n ≤ log ((n + 1) / n)` is FALSE; use
        -- `1 / (m + 1) ≤ log (m + 1) - log m` directly by reindexing!
        have hlog_step : ((n : ℝ))⁻¹ ≤ Real.log ((n : ℝ)) - Real.log ((n - 1 : ℕ) : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
            have : (1 : ℕ) ≤ n - 1 := by omega
            exact_mod_cast this
          have hratio : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - ((n : ℝ))⁻¹ := by
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub hn1, Nat.cast_one]
            rw [hcast]; field_simp [hn_pos.ne']
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos hnm1_pos hn_pos)
          rw [Real.log_div hnm1_pos.ne' hn_pos.ne', hratio] at hlog_le
          linarith
        -- Wait: we only need `∑_{m=1}^{d-1} 1/m ≤ 1 + log d`, which at `d = n + 1` has extra term `1 / n`
        -- vs `log (n + 1) - log n`, and `1/n > log((n+1)/n)`!
        -- So prove `∑_{m=1}^{d-1} 1/m ≤ 1 + log (d - 1)` for `d ≥ 2`, which IS `≤ 1 + log d`!
        have hstrong : ∀ k : ℕ, 1 ≤ k →
            ∑ m ∈ Finset.Ico 1 (k + 1), ((m : ℝ))⁻¹ ≤ 1 + Real.log (k : ℝ) := by
          intro k hk
          induction k with
          | zero => omega
          | succ j ihj =>
            by_cases hj0 : j = 0
            · subst hj0; simp
            · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
              have hs : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp)]
              have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
              have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
              have hrat : (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 - (((j + 1 : ℕ) : ℝ))⁻¹ := by
                push_cast; field_simp [hj1_pos.ne']; ring
              have hll := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
              rw [Real.log_div hj_pos.ne' hj1_pos.ne', hrat] at hll
              linarith [ihj hj1]
        have hs' := hstrong n hn1
        rw [hstep, Finset.sum_insert hnot] at hs'
        have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        linarith

/-- Square-root difference bound: `∑_{j=0}^{d-1} (√(j+1) - √j)^2 ≤ 5/4 + (1/4) ln d`. -/
private lemma sum_sqrt_diff_sq_le (d : ℕ) (hd : 1 ≤ d) :
    ∑ j : Fin d, (Real.sqrt ((j.1 + 1 : ℕ) : ℝ) - Real.sqrt (j.1 : ℝ)) ^ 2 ≤
      5 / 4 + Real.log (d : ℝ) / 4 := by
  -- Reindex to `Finset.range d`
  rw [Fin.sum_univ_eq_sum_range (fun j => (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) ^ 2) d]
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.sqrt_one, Real.sqrt_zero, sub_zero, one_pow]
  have htail : ∑ j ∈ Finset.Ico 1 d, (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ j ∈ Finset.Ico 1 d, ((j : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hsum_pos : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) := by positivity
    have hrat : Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ) =
        1 / (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']
      have h1 : (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) =
          Real.sqrt ((j + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (j : ℝ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hden : 2 * Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) := by
      have : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
      linarith
    have hsq_den : 4 * (j : ℝ) ≤ (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) ^ 2 := by
      have hsq : (2 * Real.sqrt (j : ℝ)) ^ 2 ≤ (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden 2
      have : (2 * Real.sqrt (j : ℝ)) ^ 2 = 4 * (j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hj_pos.le]; ring
      linarith
    rw [hrat, one_div, inv_pow]
    have hinv : ((Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) ^ 2)⁻¹ ≤ (4 * (j : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hsq_den
    linarith [show (1 / 4 : ℝ) * ((j : ℝ))⁻¹ = (4 * (j : ℝ))⁻¹ by ring]
  linarith [harmonic_le_one_add_log d hd]

/-- **Lemma 2(2) (Spectral Frobenius Bound for `α = 2`, Eq. (9)):**
For any finite family of unit vectors `v : ι → Rn d` (`d ≥ 1`) with positive masses `b : ι → ℝ`
having ratio `≤ 2` and satisfying the subset-merge inequality `(M-out)`, setting `k := |ι|`:
1. `‖∑ i, v i‖^2 ≤ 4 * k^{2p}`;
2. `∑ i, ∑ j, ⟪v i, v j⟫^2 ≤ 2π (5/4 + (1/4) ln d) * k^{2p}`. -/
theorem spectral_frobenius_bound {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ι → Rn d} (hv : ∀ i, ‖v i‖ = 1)
    {b : ι → ℝ} (hb_pos : ∀ i, 0 < b i) (hRatio : ∀ i j, b i ≤ 2 * b j)
    (hM : ∀ S : Finset ι, ‖∑ i ∈ S, (b i) ^ p • v i‖ ≤ (∑ i ∈ S, b i) ^ p) :
    ‖∑ i : ι, v i‖ ^ 2 ≤ 4 * (Fintype.card ι : ℝ) ^ (2 * p) ∧
    ∑ i : ι, ∑ j : ι, ⟪v i, v j⟫_ℝ ^ 2 ≤
      2 * Real.pi * (5 / 4 + Real.log (d : ℝ) / 4) * (Fintype.card ι : ℝ) ^ (2 * p) := by
  set k : ℝ := (Fintype.card ι : ℝ)
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have h2p_eq : k ^ (2 * p) = (k ^ p) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hk_nn, Real.rpow_two]
  -- Part 1: `‖∑ v i‖^2 ≤ 4 * k^{2p}`
  have hsum_bound : ‖∑ i : ι, v i‖ ^ 2 ≤ 4 * k ^ (2 * p) := by
    set u : Rn d := ∑ i : ι, v i
    have hnorm_le : ‖u‖ ≤ 2 * k ^ p := by
      by_cases hu0 : u = 0
      · rw [hu0, norm_zero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hk_nn p)
      · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hsq : ‖u‖ * ‖u‖ ≤ 2 * k ^ p * ‖u‖ := by
          calc ‖u‖ * ‖u‖ = ⟪u, u⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
            _ = ∑ i : ι, ⟪v i, u⟫_ℝ := by dsimp only [u]; rw [sum_inner]
            _ ≤ ∑ i : ι, |⟪v i, u⟫_ℝ| := Finset.sum_le_sum fun i _ => le_abs_self _
            _ ≤ 2 * k ^ p * ‖u‖ := l1_proj_bound_ratio_two hp0 hp1 hb_pos hRatio hM u
        exact le_of_mul_le_mul_right hsq hun
    rw [h2p_eq]
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hnorm_le 2
    linarith [show (2 * k ^ p) ^ 2 = 4 * (k ^ p) ^ 2 by ring]
  refine ⟨hsum_bound, ?_⟩
  -- Part 2: Self-adjoint Gram operator `T x = ∑ i, ⟪v i, x⟫ • v i`
  let T : Rn d →ₗ[ℝ] Rn d := ∑ i : ι, (innerSL ℝ (v i)).toLinearMap.smulRight (v i)
  have hT_apply : ∀ x : Rn d, T x = ∑ i : ι, ⟪v i, x⟫_ℝ • v i := fun x => by
    simp [T]
  have hT_symm : T.IsSymmetric := by
    intro x y
    rw [hT_apply, hT_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (v i)]
    ring
  have hfin : Module.finrank ℝ (Rn d) = d := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin d) ℝ (Rn d) := hT_symm.eigenvectorBasis hfin
  let lam : Fin d → ℝ := hT_symm.eigenvalues hfin
  have hTe : ∀ a : Fin d, T (e a) = lam a • e a := fun a =>
    hT_symm.apply_eigenvectorBasis hfin a
  have hlam_eq : ∀ a : Fin d, lam a = ∑ i : ι, ⟪v i, e a⟫_ℝ ^ 2 := fun a => by
    have h1 : ⟪T (e a), e a⟫_ℝ = lam a := by
      rw [hTe a, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 a, one_pow, mul_one]
    rw [← h1, hT_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, sq]
  have hlam_nn : ∀ a : Fin d, 0 ≤ lam a := fun a => by
    rw [hlam_eq a]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlam_anti : Antitone lam := hT_symm.eigenvalues_antitone hfin
  -- Frobenius trace identity: `∑_{i, j} ⟪v i, v j⟫^2 = ∑ a, (lam a)^2`
  have hfrob : ∑ i : ι, ∑ j : ι, ⟪v i, v j⟫_ℝ ^ 2 = ∑ a : Fin d, (lam a) ^ 2 := by
    have h1 : ∑ a : Fin d, (lam a) ^ 2 = ∑ a : Fin d, ⟪T (e a), T (e a)⟫_ℝ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hTe a, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 a, one_pow, mul_one, sq]
    rw [h1]
    have h2 : ∀ a : Fin d, ⟪T (e a), T (e a)⟫_ℝ =
        ∑ i : ι, ∑ j : ι, ⟪v i, e a⟫_ℝ * ⟪v j, e a⟫_ℝ * ⟪v i, v j⟫_ℝ := fun a => by
      rw [hT_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [h2]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    have hparseval : ∑ a : Fin d, ⟪v i, e a⟫_ℝ * ⟪v j, e a⟫_ℝ = ⟪v i, v j⟫_ℝ := by
      have hp := e.sum_inner_mul_inner (v i) (v j)
      simpa [real_inner_comm] using hp
    rw [hparseval, sq]
  -- Rank-`r` Gaussian projection prefix bound: `∑_{a < r} lam a ≤ √(2π) k^p √r`
  set A : ℝ := Real.sqrt (2 * Real.pi) * k ^ p
  have hpref_sqrt : ∀ r : ℕ, r ≤ d → ∑ a : Fin d with a.1 < r, lam a ≤ A * Real.sqrt (r : ℝ) := by
    intro r hr
    -- Define Gaussian vector `g_r z = ∑ b : Fin r, z b • e ⟨b.1, _⟩`
    let emb : Fin r → Fin d := fun b => ⟨b.1, by omega⟩
    let g_r : (Fin r → ℝ) → Rn d := fun z => ∑ b : Fin r, z b • e (emb b)
    have hg_norm : ∀ z : Fin r → ℝ, ‖g_r z‖ = Real.sqrt (∑ b : Fin r, (z b) ^ 2) := by
      intro z
      have hsq : ‖g_r z‖ ^ 2 = ∑ b : Fin r, (z b) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [g_r]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_sum, Finset.sum_eq_single b]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            e.orthonormal.1 (emb b), one_pow, mul_one, sq]
        · intro c _ hcb
          have hne : emb b ≠ emb c := fun h => hcb (Fin.ext (congrArg Fin.val h).symm)
          rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hne, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hg_inner : ∀ (i : ι) (z : Fin r → ℝ),
        ⟪v i, g_r z⟫_ℝ = ∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ * z b := by
      intro i z
      dsimp only [g_r]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_right]; ring
    -- Integrate `∑ i, |⟪v i, g_r z⟫| ≤ 2 * k^p * ‖g_r z‖` over `stdGauss r`
    have hint_lhs : Integrable (fun z : Fin r → ℝ =>
        ∑ i : ι, |∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ * z b|) (stdGauss r) :=
      integrable_finsetSum Finset.univ fun i _ =>
        integrable_abs_linear_comb_stdGauss r (fun b => ⟪v i, e (emb b)⟫_ℝ)
    have hrhs_int := integral_sqrt_sum_sq_stdGauss_le r
    have hpt : ∀ z : Fin r → ℝ,
        ∑ i : ι, |∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ * z b| ≤
        2 * k ^ p * Real.sqrt (∑ b : Fin r, (z b) ^ 2) := fun z => by
      have hpw := l1_proj_bound_ratio_two hp0 hp1 hb_pos hRatio hM (g_r z)
      simpa only [hg_inner, hg_norm, k] using hpw
    have hint_le : ∫ z, (∑ i : ι, |∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ * z b|) ∂(stdGauss r) ≤
        2 * k ^ p * Real.sqrt (r : ℝ) := by
      calc ∫ z, (∑ i : ι, |∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ * z b|) ∂(stdGauss r)
          ≤ ∫ z, (2 * k ^ p * Real.sqrt (∑ b : Fin r, (z b) ^ 2)) ∂(stdGauss r) :=
            integral_mono hint_lhs (hrhs_int.1.const_mul _) hpt
        _ = 2 * k ^ p * ∫ z, Real.sqrt (∑ b : Fin r, (z b) ^ 2) ∂(stdGauss r) :=
            integral_const_mul _ _
        _ ≤ 2 * k ^ p * Real.sqrt (r : ℝ) :=
            mul_le_mul_of_nonneg_left hrhs_int.2 (by positivity)
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_abs_linear_comb_stdGauss r (fun b => ⟪v i, e (emb b)⟫_ℝ)] at hint_le
    simp_rw [integral_abs_linear_comb_stdGauss] at hint_le
    rw [← Finset.mul_sum] at hint_le
    -- For each `i`, `‖P_r v_i‖² ≤ 1` implies `‖P_r v_i‖² ≤ ‖P_r v_i‖`
    have hproj_le : ∑ a : Fin d with a.1 < r, lam a ≤
        ∑ i : ι, Real.sqrt (∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ ^ 2) := by
      have hreidx : ∑ a : Fin d with a.1 < r, lam a = ∑ b : Fin r, lam (emb b) := by
        symm
        refine Finset.sum_bij (fun b _ => emb b) (fun b _ => by simp [emb])
          (fun b₁ _ b₂ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
          (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hreidx]
      simp_rw [hlam_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      set s : ℝ := ∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ ^ 2
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs_le1 : s ≤ 1 := by
        have hfull : ∑ a : Fin d, ⟪v i, e a⟫_ℝ ^ 2 = 1 := by
          have hp := e.sum_inner_mul_inner (v i) (v i)
          simp only [real_inner_self_eq_norm_sq, hv i, one_pow] at hp
          simpa [real_inner_comm, sq] using hp
        have hle_full : s ≤ ∑ a : Fin d, ⟪v i, e a⟫_ℝ ^ 2 := by
          dsimp only [s]
          have hsub : ∑ b : Fin r, ⟪v i, e (emb b)⟫_ℝ ^ 2 =
              ∑ a : Fin d with a.1 < r, ⟪v i, e a⟫_ℝ ^ 2 := by
            refine Finset.sum_bij (fun b _ => emb b) (fun b _ => by simp [emb])
              (fun b₁ _ b₂ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
              (fun a ha => ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        linarith
      calc s = Real.sqrt (s * s) := by rw [← sq, Real.sqrt_sq hs_nn]
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by nlinarith)
    have hsq_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hmul : Real.sqrt (2 / Real.pi) * ∑ a : Fin d with a.1 < r, lam a ≤
        2 * k ^ p * Real.sqrt (r : ℝ) :=
      (mul_le_mul_of_nonneg_left hproj_le hsq_pos.le).trans hint_le
    have hA_eq : Real.sqrt (2 / Real.pi) * (A * Real.sqrt (r : ℝ)) = 2 * k ^ p * Real.sqrt (r : ℝ) := by
      dsimp only [A]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsqpi_ne]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    exact le_of_mul_le_mul_left (hmul.trans_eq hA_eq.symm) hsq_pos
  -- Apply Abel majorization against `mu j = A * (√(j + 1) - √j)`
  let mu : Fin d → ℝ := fun j => A * (Real.sqrt ((j.1 + 1 : ℕ) : ℝ) - Real.sqrt (j.1 : ℝ))
  have hmu_pref : ∀ r : ℕ, r ≤ d → ∑ j : Fin d with j.1 < r, mu j = A * Real.sqrt (r : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let jm : Fin d := ⟨m, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin d => i.1 < m + 1) =
          insert jm (Finset.univ.filter fun i : Fin d => i.1 < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases heq : i.1 = m
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hi) <;> simp [jm]; omega
      rw [hfilt, Finset.sum_insert (by simp [jm]), ih (by omega)]
      simp only [mu, jm]; ring
  have hmaj := abel_majorization_sq d lam mu hlam_nn hlam_anti fun r hr => by
    rw [hmu_pref r hr]; exact hpref_sqrt r hr
  have hmu_sq : ∑ j : Fin d, (mu j) ^ 2 =
      2 * Real.pi * k ^ (2 * p) * ∑ j : Fin d, (Real.sqrt ((j.1 + 1 : ℕ) : ℝ) - Real.sqrt (j.1 : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [mu, A]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h2p_eq]
  rw [hfrob]
  calc ∑ a : Fin d, (lam a) ^ 2 ≤ ∑ j : Fin d, (mu j) ^ 2 := hmaj
    _ = 2 * Real.pi * k ^ (2 * p) *
          ∑ j : Fin d, (Real.sqrt ((j.1 + 1 : ℕ) : ℝ) - Real.sqrt (j.1 : ℝ)) ^ 2 := hmu_sq
    _ ≤ 2 * Real.pi * k ^ (2 * p) * (5 / 4 + Real.log (d : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_diff_sq_le d hd) (by positivity)
    _ = 2 * Real.pi * (5 / 4 + Real.log (d : ℝ) / 4) * k ^ (2 * p) := by ring

end GilbertSteiner.GaussianSpectral
