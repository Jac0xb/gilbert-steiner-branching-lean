module

public import GilbertSteiner.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discrete Rademacher Concentration & Probabilistic Existence (Lemma 4)

Proves Lemma 4 and the deterministic configuration existence Eq. (14) of
`scout_arxiv_gilbert_steiner.md` with the **exact same constant `1/(2n)`** by taking
`u_j ∈ {±1/√n}^n ⊂ S^{n-1}` (uniform on the discrete hypercube `Fin m → Fin n → Bool`):
- ZERO spherical Haar measure, ZERO `n`-dimensional integrals, ZERO Tonelli's theorem!
- Elementary 1D inequality `Real.cosh x ≤ Real.exp (x^2 / 2)` + 1D Gaussian MGF identity
  `Real.exp (a * y^2) = ∫ z, Real.exp (√(2a) * y * z) ∂(gaussianReal 0 1)` yields the exact
  Hubbard–Stratonovich tail bound `P(‖∑_{j ∈ J} σ_j u_j‖² ≥ s (1 + 2√(x/n) + 2x/n)) ≤ exp(-x)`.
- Union bound over `s ∈ {2..m}`, `|J| = s`, `σ ∈ {±1}^J` produces a deterministic family of unit
  vectors `u : Fin m → Rn n` satisfying Eq. (14) strictly for all `m ≥ 2`, `n ≥ 2`.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace GilbertSteiner.Concentration

open GilbertSteiner

/-! ### 1. Elementary 1D Analytic Inequalities -/

/-- `cosh x ≤ exp (x^2 / 2)` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  -- First prove for `x ≥ 0` via monotonicity of `h(t) = t * cosh t - sinh t` and `g(t) = exp(-t^2/2) * cosh t`
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [Real.cosh_neg] using this
  intro y hy
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := fun t => by
      have d1 : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have d2 := Real.hasDerivAt_sinh t
      convert d1.sub d2 using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          rw [interior_Ici] at ht
          exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht)))
    intro t ht
    have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simp only [h, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have d1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert this using 1; ring
    have d2 := d1.exp.mul (Real.hasDerivAt_cosh t)
    convert d2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg_deriv t).deriv]
        rw [interior_Ici] at ht
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh_le t (le_of_lt ht)]))
  have hgle := hg_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Real.cosh_zero, mul_one] at hgle
  have hmul := mul_le_mul_of_nonneg_left hgle (Real.exp_pos (y ^ 2 / 2)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Key Chernoff exponent positivity: `√2 * z - log (1 + √2 * z + z^2) ≥ 0` for `z ≥ 0`. -/
lemma sqrt_two_mul_sub_log_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ Real.sqrt 2 * z - Real.log (1 + Real.sqrt 2 * z + z ^ 2) := by
  let φ : ℝ → ℝ := fun t => Real.sqrt 2 * t - Real.log (1 + Real.sqrt 2 * t + t ^ 2)
  have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < 1 + Real.sqrt 2 * t + t ^ 2 := fun t ht => by positivity
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt φ (Real.sqrt 2 * t ^ 2 / (1 + Real.sqrt 2 * t + t ^ 2)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have hdp := hden_pos t (le_of_lt ht)
    have d1 : HasDerivAt (fun s : ℝ => Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have d2 : HasDerivAt (fun s : ℝ => 1 + Real.sqrt 2 * s + s ^ 2) (Real.sqrt 2 + 2 * t) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add d1).add (hasDerivAt_pow 2 t)
      convert this using 1; ring
    have dlog := d2.log hdp.ne'
    convert d1.sub dlog using 1
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq2t : Real.sqrt 2 * (Real.sqrt 2 * t) = 2 * t := by rw [← mul_assoc, hsq2]
    field_simp [hdp.ne']
    linarith
  have hcont : ContinuousOn φ (Set.Ici 0) := by
    refine (continuousOn_const.mul continuousOn_id).sub ?_
    refine ContinuousOn.log ?_ (fun t ht => (hden_pos t ht).ne')
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add (continuousOn_pow 2)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t ht).deriv]
        rw [interior_Ici] at ht
        have := hden_pos t (le_of_lt ht)
        positivity)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hz hz
  simp only [φ, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.log_one, sub_zero] at h0
  exact h0

/-- Binomial coefficient bound: `(m.choose s : ℝ) ≤ (e * m / s)^s` for `1 ≤ s`. -/
lemma nat_choose_le_exp_pow (m s : ℕ) (hs : 1 ≤ s) :
    (m.choose s : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  -- `m.choose s * s! = m.descFactorial s ≤ m^s`
  have hdesc : (m.choose s : ℝ) * (s.factorial : ℝ) ≤ (m : ℝ) ^ s := by
    have hnat : m.choose s * s.factorial ≤ m ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m s
    exact_mod_cast hnat
  -- `s^s / s! ≤ exp s = (exp 1)^s`
  have hexp_s : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 1)
    have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
    have hsingle := Finset.single_le_sum (f := fun k => (s : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem
    exact hsingle.trans hsum
  have hexp_eq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hexp_s
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  have hss_pos : (0 : ℝ) < (s : ℝ) ^ s := by positivity
  have h1 : (s : ℝ) ^ s ≤ (Real.exp 1) ^ s * (s.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hexp_s
  rw [div_pow, mul_pow, le_div_iff₀ hss_pos]
  calc (m.choose s : ℝ) * (s : ℝ) ^ s
      ≤ (m.choose s : ℝ) * ((Real.exp 1) ^ s * (s.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (Real.exp 1) ^ s * ((m.choose s : ℝ) * (s.factorial : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ s * (m : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left hdesc (by positivity)

/-! ### 2. 1D Gaussian Hubbard–Stratonovich Identities -/

/-- 1D Hubbard–Stratonovich identity: `exp(a * y^2) = E_{Z ~ N(0,1)}[exp(√(2a) * y * Z)]`. -/
private lemma exp_mul_sq_eq_integral_gaussian {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Real.exp (a * y ^ 2) =
      ∫ z : ℝ, Real.exp (Real.sqrt (2 * a) * y * z) ∂(gaussianReal 0 1) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) (Real.sqrt (2 * a) * y)
  simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
  rw [h]
  congr 1
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- 1D Gaussian quadratic MGF: `E_{Z ~ N(0,1)}[exp(c * Z^2)] = (1 - 2c)^(-1/2)` for `0 ≤ c < 1/2`. -/
private lemma integral_exp_mul_sq_gaussianReal {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) :
    Integrable (fun z : ℝ => Real.exp (c * z ^ 2)) (gaussianReal 0 1) ∧
    ∫ z : ℝ, Real.exp (c * z ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * c) ^ (-(1 / 2 : ℝ)) := by
  have hb_pos : 0 < (1 - 2 * c) / 2 := by linarith
  have hpdf_eq : (fun z : ℝ => gaussianPDFReal 0 1 z * Real.exp (c * z ^ 2)) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * c) / 2) * z ^ 2) := by
    ext z
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_vol : Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * Real.exp (c * z ^ 2)) volume := by
    rw [hpdf_eq]
    exact (integrable_exp_neg_mul_sq hb_pos).const_mul _
  have hint : Integrable (fun z : ℝ => Real.exp (c * z ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hint_vol.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), mul_comm]
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [hpdf_eq, integral_const_mul, integral_gaussian ((1 - 2 * c) / 2)]
  have h1m2c : 0 < 1 - 2 * c := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / ((1 - 2 * c) / 2) = (2 * Real.pi) / (1 - 2 * c) := by
    field_simp [h1m2c.ne']
  rw [hdiv, Real.sqrt_div (by positivity), Real.rpow_neg h1m2c.le, ← Real.sqrt_eq_rpow]
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq_ne]

/-! ### 3. Discrete Rademacher Hypercube Concentration (Lemma 4) -/

/-- Sign `{±1}` encoded by `Bool`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by cases b <;> norm_num [radSign]

/-- Unit vector in `{±1 / √n}^n ⊂ S^{n-1}` determined by a sign string `ε : Fin n → Bool`. -/
noncomputable def radVec {n : ℕ} (ε : Fin n → Bool) : Rn n :=
  WithLp.toLp 2 fun a : Fin n => radSign (ε a) / Real.sqrt (n : ℝ)

lemma norm_radVec {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) : ‖radVec ε‖ = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq : ‖radVec ε‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ a : Fin n, ‖(radVec ε).ofLp a‖ ^ 2 = ((n : ℝ))⁻¹ := fun a => by
      simp only [radVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, div_pow, radSign_sq,
        Real.sq_sqrt hn_pos.le, one_div]
    simp_rw [hterm]
    simp [hn_pos.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- 1D Rademacher average of `exp(t * ∑_{j ∈ J} σ_j ε_j)` over `ε : Fin m → Bool`. -/
private lemma rademacher_1d_mgf (m : ℕ) (J : Finset (Fin m)) (σ : Fin m → ℝ)
    (hσ : ∀ j, |σ j| = 1) (t : ℝ) :
    ∑ ε : Fin m → Bool, Real.exp (t * ∑ j ∈ J, σ j * radSign (ε j)) =
      (2 : ℝ) ^ m * (Real.cosh t) ^ J.card := by
  -- Factor `exp(t * ∑_{j ∈ J} ...)` as `∏_{j : Fin m} f j (ε j)`
  let g : Fin m → Bool → ℝ := fun j b =>
    if j ∈ J then Real.exp (t * (σ j * radSign b)) else 1
  have hprod : ∀ ε : Fin m → Bool,
      Real.exp (t * ∑ j ∈ J, σ j * radSign (ε j)) = ∏ j : Fin m, g j (ε j) := by
    intro ε
    rw [Finset.mul_sum, Real.exp_sum]
    dsimp only [g]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  have hfactor : ∀ j : Fin m, ∑ b : Bool, g j b = if j ∈ J then 2 * Real.cosh t else 2 := by
    intro j
    simp only [Fintype.sum_bool, g]
    split_ifs with hj
    · have h1 : σ j = 1 ∨ σ j = -1 := eq_or_eq_neg_of_abs_eq (hσ j)
      rw [Real.cosh_eq]
      rcases h1 with h | h <;> simp [h, radSign] <;> ring
    · norm_num
  simp_rw [hfactor]
  have hsplit : ∏ j : Fin m, (if j ∈ J then 2 * Real.cosh t else 2) =
      (∏ _j ∈ J, (2 * Real.cosh t)) * (∏ _j ∈ Finset.univ \ J, (2 : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ J)]
    congr 1
    · have hf : Finset.univ.filter (fun j : Fin m => j ∈ J) = J := by ext; simp
      rw [hf]
      refine Finset.prod_congr rfl fun j hj => by rw [if_pos hj]
    · have hf : Finset.univ.filter (fun j : Fin m => j ∉ J) = Finset.univ \ J := by
        ext; simp
      rw [hf]
      refine Finset.prod_congr rfl fun j hj => by
        rw [if_neg (Finset.mem_sdiff.mp hj).2]
  rw [hsplit, Finset.prod_const, Finset.prod_const, mul_pow]
  have hcard : J.card + (Finset.univ \ J).card = m := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  calc (2 : ℝ) ^ J.card * (Real.cosh t) ^ J.card * (2 : ℝ) ^ (Finset.univ \ J).card
      = (2 : ℝ) ^ (J.card + (Finset.univ \ J).card) * (Real.cosh t) ^ J.card := by
        rw [pow_add]; ring
    _ = (2 : ℝ) ^ m * (Real.cosh t) ^ J.card := by rw [hcard]

/-- 1D quadratic MGF bound over `ε : Fin m → Bool`. -/
private lemma rademacher_1d_quad_mgf {m n : ℕ} (hn : 1 ≤ n) (J : Finset (Fin m))
    (σ : Fin m → ℝ) (hσ : ∀ j, |σ j| = 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_lt : 2 * lam * (J.card : ℝ) < (n : ℝ)) :
    ∑ ε : Fin m → Bool,
        Real.exp (lam * ((∑ j ∈ J, σ j * radSign (ε j)) / Real.sqrt (n : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ m * (1 - 2 * lam * (J.card : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : ∀ ε : Fin m → Bool,
      Real.exp (lam * ((∑ j ∈ J, σ j * radSign (ε j)) / Real.sqrt (n : ℝ)) ^ 2) =
      ∫ z : ℝ, Real.exp ((Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z) *
        ∑ j ∈ J, σ j * radSign (ε j)) ∂(gaussianReal 0 1) := fun ε => by
    rw [exp_mul_sq_eq_integral_gaussian hlam0.le]
    congr 1; ext z; congr 1; ring
  simp_rw [h1]
  have hint_each : ∀ ε : Fin m → Bool,
      Integrable (fun z : ℝ => Real.exp ((Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z) *
        ∑ j ∈ J, σ j * radSign (ε j))) (gaussianReal 0 1) := fun ε => by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1)
      (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * ∑ j ∈ J, σ j * radSign (ε j))
    refine this.congr (Filter.Eventually.of_forall fun z => congrArg Real.exp (by ring))
  rw [← integral_finsetSum Finset.univ fun ε _ => hint_each ε]
  have hsum_eq : (fun z : ℝ => ∑ ε : Fin m → Bool,
      Real.exp ((Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z) *
        ∑ j ∈ J, σ j * radSign (ε j))) =
      fun z : ℝ => (2 : ℝ) ^ m * (Real.cosh (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)) ^ J.card := by
    ext z; exact rademacher_1d_mgf m J σ hσ _
  rw [hsum_eq]
  set c : ℝ := lam * (J.card : ℝ) / (n : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 / 2 := by
    dsimp only [c]; rw [div_lt_iff₀ hn_pos]; linarith
  have hquad := integral_exp_mul_sq_gaussianReal hc0 hc1
  have hpt : ∀ z : ℝ,
      (2 : ℝ) ^ m * (Real.cosh (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)) ^ J.card ≤
      (2 : ℝ) ^ m * Real.exp (c * z ^ 2) := fun z => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcosh := cosh_le_exp_half_sq (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)
    calc (Real.cosh (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)) ^ J.card
        ≤ (Real.exp ((Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z) ^ 2 / 2)) ^ J.card :=
          pow_le_pow_left₀ (Real.cosh_pos _).le hcosh J.card
      _ = Real.exp ((J.card : ℝ) * ((Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z) ^ 2 / 2)) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (c * z ^ 2) := by
          congr 1
          dsimp only [c]
          rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn_pos.le]
          ring
  have hint_lhs : Integrable (fun z : ℝ =>
      (2 : ℝ) ^ m * (Real.cosh (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)) ^ J.card)
      (gaussianReal 0 1) := by
    rw [← hsum_eq]
    exact integrable_finsetSum Finset.univ fun ε _ => hint_each ε
  calc ∫ z : ℝ, (2 : ℝ) ^ m * (Real.cosh (Real.sqrt (2 * lam) / Real.sqrt (n : ℝ) * z)) ^ J.card
          ∂(gaussianReal 0 1)
      ≤ ∫ z : ℝ, (2 : ℝ) ^ m * Real.exp (c * z ^ 2) ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs (hquad.1.const_mul _) hpt
    _ = (2 : ℝ) ^ m * ∫ z : ℝ, Real.exp (c * z ^ 2) ∂(gaussianReal 0 1) :=
        integral_const_mul _ _
    _ = (2 : ℝ) ^ m * (1 - 2 * c) ^ (-(1 / 2 : ℝ)) := by rw [hquad.2]
    _ = (2 : ℝ) ^ m * (1 - 2 * lam * (J.card : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [c]; congr 2; ring

/-- **Lemma 4 (Discrete Hypercube Concentration, Eq. (12)):**
Counting configurations `ε : Fin n → Fin m → Bool` (coordinate-major for clean factoring),
for any nonempty `J ⊆ Fin m` (`s = |J|`), sign vector `σ` (`|σ j| = 1`), and `x > 0`, the
fraction of configurations with `‖∑_{j ∈ J} σ_j radVec (fun a => ε a j)‖² ≥ s (1 + 2√(x/n) + 2x/n)`
is at most `exp(-x)`. -/
lemma rademacher_tail_bound {m n : ℕ} (hn : 1 ≤ n) (J : Finset (Fin m)) (hJ : 1 ≤ J.card)
    (σ : Fin m → ℝ) (hσ : ∀ j, |σ j| = 1) {x : ℝ} (hx : 0 < x) :
    let bad := Finset.univ.filter fun ε : Fin n → Fin m → Bool =>
      (J.card : ℝ) * (1 + 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)) ≤
        ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2
    (bad.card : ℝ) ≤ (2 : ℝ) ^ (n * m) * Real.exp (-x) := by
  classical
  dsimp only
  set s : ℝ := (J.card : ℝ)
  have hs_pos : 0 < s := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set η : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
  have hη_pos : 0 < η := by positivity
  set lam : ℝ := (n : ℝ) / (2 * s) * (η / (1 + η))
  have hlam0 : 0 < lam := by positivity
  have h1m : 1 - 2 * lam * s / (n : ℝ) = (1 + η)⁻¹ := by
    dsimp only [lam]
    field_simp [hs_pos.ne', hn_pos.ne', (show 1 + η ≠ 0 by linarith)]
    ring
  have hlam_lt : 2 * lam * s < (n : ℝ) := by
    have : 0 < 1 - 2 * lam * s / (n : ℝ) := by rw [h1m]; positivity
    have : 2 * lam * s / (n : ℝ) < 1 := by linarith
    exact (div_lt_one hn_pos).mp this
  -- Factor `∑_{ε : Fin n → Fin m → Bool} exp(lam * ‖Y ε‖^2)` across coordinates `a : Fin n`
  have hnorm_sq : ∀ ε : Fin n → Fin m → Bool,
      ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2 =
      ∑ a : Fin n, ((∑ j ∈ J, σ j * radSign (ε a j)) / Real.sqrt (n : ℝ)) ^ 2 := fun ε => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcoord : (∑ j ∈ J, σ j • radVec (fun a => ε a j)).ofLp a =
        (∑ j ∈ J, σ j * radSign (ε a j)) / Real.sqrt (n : ℝ) := by
      have hlin : ∀ S : Finset (Fin m),
          (∑ j ∈ S, σ j • radVec (fun a => ε a j)).ofLp a =
          (∑ j ∈ S, σ j * radSign (ε a j)) / Real.sqrt (n : ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, ih, add_div]
          simp only [radVec, WithLp.ofLp_toLp]; ring
      exact hlin J
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have hmgf : ∑ ε : Fin n → Fin m → Bool,
      Real.exp (lam * ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) ≤
      (2 : ℝ) ^ (n * m) * (1 + η) ^ ((n : ℝ) / 2) := by
    have hfactor : ∑ ε : Fin n → Fin m → Bool,
        Real.exp (lam * ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) =
        ∏ _a : Fin n, ∑ row : Fin m → Bool,
          Real.exp (lam * ((∑ j ∈ J, σ j * radSign (row j)) / Real.sqrt (n : ℝ)) ^ 2) := by
      have hterm : ∀ ε : Fin n → Fin m → Bool,
          Real.exp (lam * ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) =
          ∏ a : Fin n, Real.exp (lam * ((∑ j ∈ J, σ j * radSign (ε a j)) / Real.sqrt (n : ℝ)) ^ 2) := by
        intro ε; rw [hnorm_sq, Finset.mul_sum, Real.exp_sum]
      simp_rw [hterm]
      exact (Fintype.prod_sum (fun (_ : Fin n) (row : Fin m → Bool) =>
        Real.exp (lam * ((∑ j ∈ J, σ j * radSign (row j)) / Real.sqrt (n : ℝ)) ^ 2))).symm
    rw [hfactor]
    have h1d := rademacher_1d_quad_mgf hn J σ hσ hlam0 hlam_lt
    rw [h1m] at h1d
    have hinv_pow : ((1 + η)⁻¹) ^ (-(1 / 2 : ℝ)) = (1 + η) ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv]
    rw [hinv_pow] at h1d
    calc ∏ _a : Fin n, ∑ row : Fin m → Bool,
            Real.exp (lam * ((∑ j ∈ J, σ j * radSign (row j)) / Real.sqrt (n : ℝ)) ^ 2)
        = (∑ row : Fin m → Bool,
            Real.exp (lam * ((∑ j ∈ J, σ j * radSign (row j)) / Real.sqrt (n : ℝ)) ^ 2)) ^ n := by
          simp
      _ ≤ ((2 : ℝ) ^ m * (1 + η) ^ (1 / 2 : ℝ)) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1d n
      _ = (2 : ℝ) ^ (n * m) * (1 + η) ^ ((n : ℝ) / 2) := by
          rw [mul_pow, ← pow_mul, mul_comm m n, ← Real.rpow_natCast ((1 + η) ^ (1 / 2 : ℝ)) n,
            ← Real.rpow_mul (by linarith)]
          congr 2; ring
  -- Markov's inequality
  set bad := Finset.univ.filter fun ε : Fin n → Fin m → Bool =>
    s * (1 + η) ≤ ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2
  have hbad_eq : (Finset.univ.filter fun ε : Fin n → Fin m → Bool =>
      (J.card : ℝ) * (1 + 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)) ≤
        ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) = bad := by
    ext ε; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, s, η, add_assoc]
  rw [hbad_eq]
  have hmarkov : (bad.card : ℝ) * Real.exp (lam * (s * (1 + η))) ≤
      (2 : ℝ) ^ (n * m) * (1 + η) ^ ((n : ℝ) / 2) := by
    calc (bad.card : ℝ) * Real.exp (lam * (s * (1 + η)))
        = ∑ _ε ∈ bad, Real.exp (lam * (s * (1 + η))) := by simp
      _ ≤ ∑ ε ∈ bad, Real.exp (lam * ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) :=
          Finset.sum_le_sum fun ε hε =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hε).2 hlam0.le)
      _ ≤ ∑ ε : Fin n → Fin m → Bool,
            Real.exp (lam * ‖∑ j ∈ J, σ j • radVec (fun a => ε a j)‖ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ (n * m) * (1 + η) ^ ((n : ℝ) / 2) := hmgf
  -- Compare exponents: `lam * s * (1 + η) - (n / 2) * log (1 + η) ≥ x`
  have hexp_ge : x ≤ lam * (s * (1 + η)) - ((n : ℝ) / 2) * Real.log (1 + η) := by
    have hls : lam * (s * (1 + η)) = (n : ℝ) / 2 * η := by
      dsimp only [lam]
      field_simp [hs_pos.ne', (show 1 + η ≠ 0 by linarith)]
    rw [hls]
    set z : ℝ := Real.sqrt (2 * x / (n : ℝ))
    have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
    have hz_sq : z ^ 2 = 2 * x / (n : ℝ) := Real.sq_sqrt (by positivity)
    have hη_eq : η = Real.sqrt 2 * z + z ^ 2 := by
      dsimp only [η, z]
      rw [hz_sq, show 2 * x / (n : ℝ) = 2 * (x / (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith [hsq2]
    have hphi := sqrt_two_mul_sub_log_nonneg hz_nn
    rw [show 1 + Real.sqrt 2 * z + z ^ 2 = 1 + η by linarith [hη_eq]] at hphi
    have hdiff : η - Real.log (1 + η) ≥ 2 * x / (n : ℝ) := by
      rw [hη_eq, hz_sq] at *; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    have hxn : (n : ℝ) / 2 * (2 * x / (n : ℝ)) = x := by field_simp [hn_pos.ne']
    linarith
  have h1η_eq : (1 + η) ^ ((n : ℝ) / 2) = Real.exp (((n : ℝ) / 2) * Real.log (1 + η)) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [h1η_eq] at hmarkov
  have hdiv : (bad.card : ℝ) ≤
      (2 : ℝ) ^ (n * m) * Real.exp (((n : ℝ) / 2) * Real.log (1 + η) - lam * (s * (1 + η))) := by
    have hpos := Real.exp_pos (lam * (s * (1 + η)))
    rw [Real.exp_sub, ← mul_div_assoc]
    exact (le_div_iff₀ hpos).mpr hmarkov
  calc (bad.card : ℝ)
      ≤ (2 : ℝ) ^ (n * m) * Real.exp (((n : ℝ) / 2) * Real.log (1 + η) - lam * (s * (1 + η))) := hdiv
    _ ≤ (2 : ℝ) ^ (n * m) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-! ### 4. Union Bound & Deterministic Existence (Eq. (14)) -/

/-- **Existence of Good Deterministic Unit Vectors (Eq. (14)):**
For every `n ≥ 2` and `m ≥ 2`, there exist `m` unit vectors `u : Fin m → Rn n` such that for
every subset `J ⊆ Fin m` of size `s = |J| ≥ 2` and every sign choice `σ : Fin m → ℝ` (`|σ j| = 1`),
`‖∑ j ∈ J, σ j • u j‖² < s * (1 + 2 √(x_s / n) + 2 x_s / n)`
where `x_s := s * ln (e * (2m) / s) + s + 3`. -/
theorem exists_good_unit_vectors {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ u : Fin m → Rn n, (∀ j, ‖u j‖ = 1) ∧
      ∀ (J : Finset (Fin m)), 2 ≤ J.card →
        ∀ (σ : Fin m → ℝ), (∀ j, |σ j| = 1) →
          let s : ℝ := (J.card : ℝ)
          let xs : ℝ := s * Real.log (Real.exp 1 * (2 * (m : ℝ)) / s) + s + 3
          ‖∑ j ∈ J, σ j • u j‖ ^ 2 <
            s * (1 + 2 * Real.sqrt (xs / (n : ℝ)) + 2 * xs / (n : ℝ)) := by
  classical
  -- Note: `σ` only enters `∑ j ∈ J, σ j • u j` via `j ∈ J`, so index signed subsets by
  -- pairs `(J, τ)` where `J ⊆ Fin m` (`2 ≤ J.card`) and `τ : Fin m → Bool` with `∀ j ∉ J, τ j = false`
  -- Better: index by `(s ∈ Icc 2 m, J ∈ powersetCard s univ, τ : {j // j ∈ J} → Bool)`
  let xVal : ℕ → ℝ := fun s =>
    (s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ)) + (s : ℝ) + 3
  have hxVal_pos : ∀ s, 2 ≤ s → s ≤ m → 0 < xVal s := fun s hs hsm => by
    dsimp only [xVal]
    have hratio : 1 ≤ Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ) := by
      rw [one_le_div (by positivity)]
      have hsmR : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr zero_le_one
      nlinarith
    have hlog : 0 ≤ Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ)) := Real.log_nonneg hratio
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  -- Define bad event for each `(J, τ)` where `τ : Fin m → Bool` agrees on `J`
  -- To keep cardinality exact (`2^s`), map `τ : {j // j ∈ J} → Bool` to `extSign J τ : Fin m → ℝ`
  let extSign : (J : Finset (Fin m)) → ({j // j ∈ J} → Bool) → Fin m → ℝ :=
    fun J τ j => if h : j ∈ J then radSign (τ ⟨j, h⟩) else 1
  have hextSign_abs : ∀ J τ j, |extSign J τ j| = 1 := fun J τ j => by
    dsimp only [extSign]
    split_ifs with h
    · cases τ ⟨j, h⟩ <;> norm_num [radSign]
    · norm_num
  let badFor : (J : Finset (Fin m)) → ({j // j ∈ J} → Bool) → Finset (Fin n → Fin m → Bool) :=
    fun J τ => Finset.univ.filter fun ε =>
      (J.card : ℝ) * (1 + 2 * Real.sqrt (xVal J.card / (n : ℝ)) + 2 * xVal J.card / (n : ℝ)) ≤
        ‖∑ j ∈ J, extSign J τ j • radVec (fun a => ε a j)‖ ^ 2
  let badAll : Finset (Fin n → Fin m → Bool) :=
    (Finset.Icc 2 m).biUnion fun s =>
      ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun J =>
        Finset.univ.biUnion fun τ : {j // j ∈ J} → Bool => badFor J τ
  -- Bound `badAll.card < 2 ^ (n * m)`
  have hbad_lt : (badAll.card : ℝ) < (2 : ℝ) ^ (n * m) := by
    have hcard_ub : (badAll.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 2 m,
          ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ) := by
      have h1 : badAll.card ≤ ∑ s ∈ Finset.Icc 2 m,
          (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun J =>
            Finset.univ.biUnion fun τ : {j // j ∈ J} → Bool => badFor J τ).card :=
        Finset.card_biUnion_le
      have h2 : ∀ s ∈ Finset.Icc 2 m,
          (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun J =>
            Finset.univ.biUnion fun τ : {j // j ∈ J} → Bool => badFor J τ).card ≤
          ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ τ : {j // j ∈ J} → Bool, (badFor J τ).card := fun s _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun J _ => Finset.card_biUnion_le)
      exact_mod_cast h1.trans (Finset.sum_le_sum h2)
    have hterm_ub : ∀ s ∈ Finset.Icc 2 m,
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ) ≤
        (2 : ℝ) ^ (n * m) * Real.exp (-(s : ℝ) - 3) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
      have hxpos := hxVal_pos s hs2 hsm
      have hinner : ∀ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ) ≤
          (2 : ℝ) ^ s * ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s)) := by
        intro J hJ
        have hJcard : J.card = s := (Finset.mem_powersetCard.mp hJ).2
        calc ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ)
            ≤ ∑ _τ : {j // j ∈ J} → Bool, ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s)) := by
              refine Finset.sum_le_sum fun τ _ => ?_
              have htb := rademacher_tail_bound (by omega : 1 ≤ n) J (by omega)
                (extSign J τ) (hextSign_abs J τ) hxpos
              simpa only [badFor, hJcard] using htb
          _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s)) := by
              simp [Fintype.card_fun, Fintype.card_coe, hJcard]
      calc ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ)
          ≤ ∑ _J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              ((2 : ℝ) ^ s * ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s))) :=
            Finset.sum_le_sum hinner
        _ = (m.choose s : ℝ) * (2 : ℝ) ^ s * ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s)) := by
            simp [Finset.card_powersetCard, Fintype.card_fin]; ring
        _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (2 : ℝ) ^ s *
              ((2 : ℝ) ^ (n * m) * Real.exp (-xVal s)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (nat_choose_le_exp_pow m s (by omega)) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^ (n * m) * Real.exp (-(s : ℝ) - 3) := by
            have hbase_pos : 0 < Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ) := by positivity
            have hpow : (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (2 : ℝ) ^ s =
                Real.exp ((s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ))) := by
              rw [← mul_pow,
                show Real.exp 1 * (m : ℝ) / (s : ℝ) * 2 = Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ) by ring,
                ← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
            rw [hpow]
            dsimp only [xVal]
            calc Real.exp ((s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ))) *
                  ((2 : ℝ) ^ (n * m) *
                    Real.exp (-((s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ)) + (s : ℝ) + 3)))
                = (2 : ℝ) ^ (n * m) *
                  (Real.exp ((s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ))) *
                    Real.exp (-((s : ℝ) * Real.log (Real.exp 1 * (2 * (m : ℝ)) / (s : ℝ)) + (s : ℝ) + 3))) := by ring
              _ = (2 : ℝ) ^ (n * m) * Real.exp (-(s : ℝ) - 3) := by
                  rw [← Real.exp_add]; congr 2; ring
    have hsum_exp_lt : ∑ s ∈ Finset.Icc 2 m, Real.exp (-(s : ℝ) - 3) < 1 := by
      -- Bound `∑_{s=2}^m exp(-s - 3) ≤ (1/2)^5 * ∑_{k=0}^{m-2} (1/2)^k < 2 * (1/2)^5 = 1/16 < 1`
      -- using `Real.exp (-1) ≤ 1 / 2` (`2 ≤ e`)!
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) he2
      have hterm_half : ∀ s : ℕ, Real.exp (-(s : ℝ) - 3) ≤ (1 / 2 : ℝ) ^ (s + 3) := fun s => by
        rw [show -(s : ℝ) - 3 = ((s + 3 : ℕ) : ℝ) * (-1) by push_cast; ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half (s + 3)
      have hgeom : ∑ s ∈ Finset.Icc 2 m, (1 / 2 : ℝ) ^ (s + 3) < 1 := by
        have hsub : Finset.Icc 2 m ⊆ Finset.range (m + 1) := fun x hx =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)
        have hle1 : ∑ s ∈ Finset.Icc 2 m, (1 / 2 : ℝ) ^ (s + 3) ≤
            ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (s + 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hsum_eq : ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (s + 3) =
            (1 / 8 : ℝ) * ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [pow_add]; ring
        have hgs := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (m + 1)
        have hlt2 : ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ s < 2 := by
          rw [hgs]
          have hsimp : ((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by
            ring
          rw [hsimp]
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
          linarith
        linarith
      exact (Finset.sum_le_sum fun s _ => hterm_half s).trans_lt hgeom
    calc (badAll.card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 2 m,
            ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
              ∑ τ : {j // j ∈ J} → Bool, ((badFor J τ).card : ℝ) := hcard_ub
      _ ≤ ∑ s ∈ Finset.Icc 2 m, (2 : ℝ) ^ (n * m) * Real.exp (-(s : ℝ) - 3) :=
          Finset.sum_le_sum hterm_ub
      _ = (2 : ℝ) ^ (n * m) * ∑ s ∈ Finset.Icc 2 m, Real.exp (-(s : ℝ) - 3) :=
          (Finset.mul_sum _ _ _).symm
      _ < (2 : ℝ) ^ (n * m) * 1 := mul_lt_mul_of_pos_left hsum_exp_lt (by positivity)
      _ = (2 : ℝ) ^ (n * m) := mul_one _
  -- Since `badAll.card < Fintype.card (Fin n → Fin m → Bool)`, there exists a good `ε ∉ badAll`
  have huniv_card : (Fintype.card (Fin n → Fin m → Bool) : ℝ) = (2 : ℝ) ^ (n * m) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm]
  have hbad_lt_nat : badAll.card < (Finset.univ : Finset (Fin n → Fin m → Bool)).card := by
    have : (badAll.card : ℝ) < ((Finset.univ : Finset (Fin n → Fin m → Bool)).card : ℝ) := by
      rw [Finset.card_univ, huniv_card]; exact hbad_lt
    exact_mod_cast this
  obtain ⟨ε, _, hε_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  -- Extract deterministic unit vectors `u j := radVec (fun a => ε a j)`
  refine ⟨fun j => radVec (fun a => ε a j), fun j => norm_radVec (by omega) _, ?_⟩
  intro J hJ σ hσ
  have hJ_le_m : J.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  -- Encode `σ|_J` as `τ : {j // j ∈ J} → Bool`
  let τ : {j // j ∈ J} → Bool := fun j => decide (σ j.1 = 1)
  have hsum_eq : ∑ j ∈ J, σ j • radVec (fun a => ε a j) =
      ∑ j ∈ J, extSign J τ j • radVec (fun a => ε a j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    dsimp only [extSign, τ]
    rw [dif_pos hj]
    rcases eq_or_eq_neg_of_abs_eq (hσ j) with h1 | hm1
    · simp [h1, radSign]
    · simp [hm1, radSign]
  rw [hsum_eq]
  have hnot_bad : ε ∉ badFor J τ := by
    intro hmem
    apply hε_not
    simp only [badAll, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.mem_univ, true_and]
    exact ⟨J.card, ⟨hJ, hJ_le_m⟩, J, ⟨Finset.subset_univ J, rfl⟩, τ, hmem⟩
  simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_bad
  exact hnot_bad

end GilbertSteiner.Concentration
