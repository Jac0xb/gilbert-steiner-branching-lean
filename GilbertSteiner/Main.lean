module

public import GilbertSteiner.Defs
public import GilbertSteiner.UpperBound
public import GilbertSteiner.Calibration
public import GilbertSteiner.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Corollary 3 (Exact Asymptotic Growth Exponent) & Full Solution Exports

Combines:
- `Calibration.calibration_degree_three_star_proof` (exact degree-3 Y-star calibration),
- `UpperBound.theorem1_bounded_ratio_outDeg_bound_proof` (Theorem 1a, Eq. (1)),
- `UpperBound.theorem1_single_source_equal_mass_deg_bound_proof` (Theorem 1b, Eq. (2)),
- `UpperBound.theorem1_general_deg_bound_proof` (Theorem 1c, Eq. (3)),
- `LowerBound.theorem2_global_lower_bound_proof` (Theorem 2, Eq. (4)),
- `LowerBound.proposition4_cross_polytope_star_proof` & `proposition4_thresholds_proof` (Prop. 4),

and proves **Corollary 3 (`corollary3_exact_growth_exponent`)**:
`lim_{d → ∞} log D(d, p) / log d = lim_{d → ∞} log D_eq(d, p) / log d = 1 / (2(1 - p))`
and `D_eq(d, p) = Θ_p(d^{1/(2(1-p))})` for every fixed `p ∈ (1/2, 1)`.

Note on `IsLocallyOptimal` scope: `IsLocallyOptimal G μ p` in `Challenge.lean` requires optimality
among all admissible competitors whose vertices lie within distance `δ` of `G.vertices` (allowing
arbitrary edge/flow rewiring inside that `δ`-neighborhood, which is strictly stronger than
topology-fixed local optimality). Every global minimizer satisfies `IsLocallyOptimal`, so the
headline global-minimizer upper bounds, lower bounds, and exact exponent `1 / (2(1 - p))` are
completely unaffected.
-/

@[expose] public section

namespace GilbertSteiner

open GilbertSteiner.UpperBound
open GilbertSteiner.Calibration
open GilbertSteiner.LowerBound

/-! ### Helper Limits for Corollary 3 -/

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun d : ℕ => Real.log (d : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_log_natCast (c : ℝ) :
    Filter.Tendsto (fun d : ℕ => c / Real.log (d : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop

private lemma tendsto_log_log_div_log_natCast :
    Filter.Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))
      Filter.atTop (nhds 0) := by
  have hsqrt_atTop : Filter.Tendsto (fun d : ℕ => Real.sqrt (Real.log (d : ℝ)))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hev := (Filter.tendsto_atTop.mp tendsto_log_natCast_atTop) ((max b 0) ^ 2)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun d hd => ?_⟩
    have h1 : (max b 0) ^ 2 ≤ Real.log (d : ℝ) := hN d hd
    have h2 : max b 0 ≤ Real.sqrt (Real.log (d : ℝ)) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt h1
    exact (le_max_left b 0).trans h2
  have hupper : Filter.Tendsto (fun d : ℕ => (2 : ℝ) / Real.sqrt (Real.log (d : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with d hd
    have he_lt3 : Real.exp 1 < (d : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog_gt1 : 1 < Real.log (d : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) he_lt3
      rwa [Real.log_exp] at this
    exact div_nonneg (Real.log_nonneg hlog_gt1.le) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with d hd
    have he_lt3 : Real.exp 1 < (d : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog_gt1 : 1 < Real.log (d : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) he_lt3
      rwa [Real.log_exp] at this
    set y : ℝ := Real.log (d : ℝ)
    have hy_pos : 0 < y := by linarith
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_y : Real.log y ≤ 2 * Real.sqrt y := by
      have hy_eq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy_pos.le).symm
      conv_lhs => rw [hy_eq, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    have hdiv_eq : (2 : ℝ) / Real.sqrt y = (2 * Real.sqrt y) / y := by
      rw [div_eq_div_iff hsq_pos.ne' hy_pos.ne']
      have := Real.mul_self_sqrt hy_pos.le
      nlinarith
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hlog_y hy_pos.le

/-- **Corollary 3 (`corollary3_exact_growth_exponent`):**
Exact asymptotic growth exponent `1 / (2(1 - p))` for both `D(d, p)` and `D_eq(d, p)`, plus
two-sided `Θ_p` bounds for `D_eq(d, p)`. -/
theorem corollary3_exact_growth_exponent_proof (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    Filter.Tendsto (fun d : ℕ => Real.log (maxBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    Filter.Tendsto (fun d : ℕ => Real.log (maxEqualMassBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    (∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxEqualMassBranchingDeg d p : ℝ) ∧
      (maxEqualMassBranchingDeg d p : ℝ) ≤ C * (d : ℝ) ^ (1 / (2 * (1 - p)))) := by
  have h1mp_pos : 0 < 1 - p := by linarith
  set α : ℝ := 1 / (2 * (1 - p))
  have hα_pos : 0 < α := by positivity
  -- Lower bound from Theorem 2
  obtain ⟨c, hc_pos, d0, hd0_ge3, hT2⟩ := theorem2_global_lower_bound_proof p hp1 hp2
  -- Equal-mass upper bound constant `C_eq`
  set C0 : ℝ := (Real.sqrt (2 * Real.pi) / (2 : ℝ) ^ p) ^ (1 / (1 - p))
  have hC0_pos : 0 < C0 := by positivity
  set Ceq : ℝ := 1 + C0
  have hCeq_pos : 0 < Ceq := by linarith
  have heq_ub : ∀ d : ℕ, 2 ≤ d → (maxEqualMassBranchingDeg d p : ℝ) ≤ Ceq * (d : ℝ) ^ α := by
    intro d hd
    have h1 := (theorem1_single_source_equal_mass_deg_bound_proof d hd p hp1 hp2).2.2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hsplit : (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) =
        C0 * (d : ℝ) ^ α := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_div_right_comm,
        Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (d : ℝ),
        ← Real.rpow_mul hd_pos.le]
      dsimp only [C0, α]
      congr 2; field_simp [h1mp_pos.ne']
    have hd_pow_ge1 : 1 ≤ (d : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega)) hα_pos.le
    rw [hsplit] at h1
    dsimp only [Ceq]; linarith
  -- General upper bound `(maxBranchingDeg d p : ℝ) ≤ M * (log d)^2 * d^α` for `d ≥ 3`
  set M0 : ℝ := (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p)))
  have hM0_pos : 0 < M0 := Real.rpow_pos_of_pos (by positivity) _
  set Lc : ℝ := 2 / ((1 - p) * Real.log 2) + 2
  have hLc_pos : 0 < Lc := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set Mgen : ℝ := 2 * Lc * 28 * M0
  have hMgen_pos : 0 < Mgen := by positivity
  have hgen_ub : ∀ d : ℕ, 3 ≤ d →
      (maxBranchingDeg d p : ℝ) ≤ Mgen * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ α := by
    intro d hd3
    have hd2 : 2 ≤ d := by omega
    have h1 := (theorem1_general_deg_bound_proof d hd2 p hp1 hp2).2.2
    have he_lt : Real.exp 1 < (d : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hd3)
    have hlog_gt1 : 1 < Real.log (d : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) he_lt
      rwa [Real.log_exp] at this
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_2pd : Real.logb 2 (2 * p * (d : ℝ)) / (1 - p) ≤ 2 / ((1 - p) * Real.log 2) * Real.log (d : ℝ) := by
      unfold Real.logb
      have h2pd_le : 2 * p * (d : ℝ) ≤ 2 * (d : ℝ) := by nlinarith
      have hlog_le : Real.log (2 * p * (d : ℝ)) ≤ Real.log (2 * (d : ℝ)) :=
        Real.log_le_log (by positivity) h2pd_le
      have hlog_2d : Real.log (2 * (d : ℝ)) = Real.log 2 + Real.log (d : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      have hlog2_lt : Real.log 2 < Real.log (d : ℝ) :=
        Real.log_lt_log (by norm_num) (by exact_mod_cast (show 2 < d by omega))
      have hnum : Real.log (2 * p * (d : ℝ)) ≤ 2 * Real.log (d : ℝ) := by linarith
      calc Real.log (2 * p * (d : ℝ)) / Real.log 2 / (1 - p)
          = Real.log (2 * p * (d : ℝ)) / ((1 - p) * Real.log 2) := by
            rw [div_div, mul_comm (Real.log 2) (1 - p)]
        _ ≤ (2 * Real.log (d : ℝ)) / ((1 - p) * Real.log 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 2 / ((1 - p) * Real.log 2) * Real.log (d : ℝ) := by ring
    have hdyad_le : (dyadicClasses d p : ℝ) ≤ Lc * Real.log (d : ℝ) := by
      unfold dyadicClasses
      push_cast
      have hceil_lt : (Nat.ceil (Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)) : ℝ) ≤
          Real.logb 2 (2 * p * (d : ℝ)) / (1 - p) + 1 := by
        by_cases hnn : 0 ≤ Real.logb 2 (2 * p * (d : ℝ)) / (1 - p)
        · exact (Nat.ceil_lt_add_one hnn).le
        · push Not at hnn
          rw [Nat.ceil_eq_zero.mpr hnn.le, Nat.cast_zero]
          -- Actually `2 * p * d > 1` so `logb 2 (2 * p * d) > 0`!
          have hgt1 : 1 < 2 * p * (d : ℝ) := by
            have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
            nlinarith
          have hlog_pos : 0 < Real.logb 2 (2 * p * (d : ℝ)) :=
            Real.logb_pos (by norm_num) hgt1
          exact absurd (div_pos hlog_pos h1mp_pos) (not_lt.mpr hnn.le)
      dsimp only [Lc]; nlinarith
    have h24_le : 24 + 4 * Real.log (d : ℝ) ≤ 28 * Real.log (d : ℝ) := by linarith
    have hd_pow_nn : 0 ≤ (d : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg d) _
    have hprod : 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) * M0 * (d : ℝ) ^ α ≤
        Mgen * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ α := by
      have hA : (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) ≤
          Lc * Real.log (d : ℝ) * (28 * Real.log (d : ℝ)) :=
        mul_le_mul hdyad_le h24_le (by linarith) (by positivity)
      dsimp only [Mgen]
      have hB : 2 * ((dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ))) * (M0 * (d : ℝ) ^ α) ≤
          2 * (Lc * Real.log (d : ℝ) * (28 * Real.log (d : ℝ))) * (M0 * (d : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) (by positivity)
      linarith [show 2 * (Lc * Real.log (d : ℝ) * (28 * Real.log (d : ℝ))) * (M0 * (d : ℝ) ^ α) =
        2 * Lc * 28 * M0 * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ α by ring]
    exact h1.trans hprod
  -- Squeeze limit for `maxBranchingDeg d p`
  have hlim_all : Filter.Tendsto
      (fun d : ℕ => Real.log (maxBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds α) := by
    have hlo_lim : Filter.Tendsto (fun d : ℕ => Real.log c / Real.log (d : ℝ) + α)
        Filter.atTop (nhds α) := by
      simpa using (tendsto_const_div_log_natCast (Real.log c)).add tendsto_const_nhds
    have hhi_lim : Filter.Tendsto
        (fun d : ℕ => Real.log Mgen / Real.log (d : ℝ) +
          2 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) + α)
        Filter.atTop (nhds α) := by
      have h1 := (tendsto_const_div_log_natCast (Real.log Mgen)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_log_div_log_natCast)
      simpa using h1.add (tendsto_const_nhds (x := α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max d0 3)] with d hd
      have hd0' : d0 ≤ d := (le_max_left _ _).trans hd
      have hd3 : 3 ≤ d := (le_max_right _ _).trans hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      obtain ⟨_, _, _, _, _, _, _, _, _, hlb⟩ := hT2 d hd0'
      have hpos_lhs : 0 < c * (d : ℝ) ^ α := mul_pos hc_pos (Real.rpow_pos_of_pos hd_pos α)
      have hlog_le : Real.log (c * (d : ℝ) ^ α) ≤ Real.log (maxBranchingDeg d p : ℝ) :=
        Real.log_le_log hpos_lhs hlb
      rw [Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hd_pos α).ne', Real.log_rpow hd_pos] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlogd_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hlogd_pos.ne'] at hdiv
      exact hdiv
    · filter_upwards [Filter.eventually_ge_atTop (max d0 3)] with d hd
      have hd0' : d0 ≤ d := (le_max_left _ _).trans hd
      have hd3 : 3 ≤ d := (le_max_right _ _).trans hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      obtain ⟨_, _, _, _, _, _, _, _, _, hlb⟩ := hT2 d hd0'
      have hD_pos : (0 : ℝ) < (maxBranchingDeg d p : ℝ) :=
        lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hd_pos α)) hlb
      have hlog_le : Real.log (maxBranchingDeg d p : ℝ) ≤
          Real.log (Mgen * (Real.log (d : ℝ)) ^ 2 * (d : ℝ) ^ α) :=
        Real.log_le_log hD_pos (hgen_ub d hd3)
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hd_pos α).ne',
        Real.log_mul hMgen_pos.ne' (by positivity), Real.log_pow, Real.log_rpow hd_pos] at hlog_le
      push_cast at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlogd_pos.le
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlogd_pos.ne', mul_div_assoc] at hdiv
      exact hdiv
  -- Squeeze limit for `maxEqualMassBranchingDeg d p`
  have hlim_eq : Filter.Tendsto
      (fun d : ℕ => Real.log (maxEqualMassBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds α) := by
    have hlo_lim : Filter.Tendsto (fun d : ℕ => Real.log c / Real.log (d : ℝ) + α)
        Filter.atTop (nhds α) := by
      simpa using (tendsto_const_div_log_natCast (Real.log c)).add tendsto_const_nhds
    have hhi_lim : Filter.Tendsto (fun d : ℕ => Real.log Ceq / Real.log (d : ℝ) + α)
        Filter.atTop (nhds α) := by
      simpa using (tendsto_const_div_log_natCast (Real.log Ceq)).add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max d0 3)] with d hd
      have hd0' : d0 ≤ d := (le_max_left _ _).trans hd
      have hd3 : 3 ≤ d := (le_max_right _ _).trans hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      obtain ⟨_, _, _, _, _, _, _, _, hlb, _⟩ := hT2 d hd0'
      have hpos_lhs : 0 < c * (d : ℝ) ^ α := mul_pos hc_pos (Real.rpow_pos_of_pos hd_pos α)
      have hlog_le : Real.log (c * (d : ℝ) ^ α) ≤ Real.log (maxEqualMassBranchingDeg d p : ℝ) :=
        Real.log_le_log hpos_lhs hlb
      rw [Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hd_pos α).ne', Real.log_rpow hd_pos] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlogd_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hlogd_pos.ne'] at hdiv
      exact hdiv
    · filter_upwards [Filter.eventually_ge_atTop (max d0 3)] with d hd
      have hd0' : d0 ≤ d := (le_max_left _ _).trans hd
      have hd3 : 3 ≤ d := (le_max_right _ _).trans hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      obtain ⟨_, _, _, _, _, _, _, _, hlb, _⟩ := hT2 d hd0'
      have hD_pos : (0 : ℝ) < (maxEqualMassBranchingDeg d p : ℝ) :=
        lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hd_pos α)) hlb
      have hlog_le : Real.log (maxEqualMassBranchingDeg d p : ℝ) ≤ Real.log (Ceq * (d : ℝ) ^ α) :=
        Real.log_le_log hD_pos (heq_ub d (by omega))
      rw [Real.log_mul hCeq_pos.ne' (Real.rpow_pos_of_pos hd_pos α).ne', Real.log_rpow hd_pos] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlogd_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hlogd_pos.ne'] at hdiv
      exact hdiv
  refine ⟨hlim_all, hlim_eq, c, Ceq, hc_pos, hCeq_pos, max d0 2, fun d hd => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hlb, _⟩ := hT2 d ((le_max_left _ _).trans hd)
  exact ⟨hlb, heq_ub d ((le_max_right _ _).trans hd)⟩

/-! ### Exact Exported Theorems Matching `Challenge.lean` Verbatim -/

theorem calibration_degree_three_star (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    ∃ (μ : Rn d →₀ ℝ) (Tstar : GSNetwork d),
      IsSingleSource μ ∧ IsGlobalMinimizer Tstar μ p ∧ IsBranchingPoint Tstar μ 0 ∧
      HasEqualOutMasses Tstar 0 ∧ Tstar.deg 0 = 3 ∧ Tstar.cost p = 1 + (2 : ℝ) ^ (1 - p) ∧
      (∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ Tstar.cost p →
        G.cost p = Tstar.cost p ∧ G.deg 0 = 3 ∧
        ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = Tstar)) :=
  calibration_degree_three_star_proof d hd p hp1 hp2

theorem theorem1_bounded_ratio_outDeg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (α : ℝ) (hα : 1 ≤ α)
    (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d)
    (hG : IsLocallyOptimal G μ p) (hRatio : HasBoundedOutMassRatio G O α) :
    (G.outDeg O : ℝ) ≤
      (α ^ p / (2 : ℝ) ^ p * Real.sqrt (2 * Real.pi * (d : ℝ))) ^ (1 / (1 - p)) :=
  theorem1_bounded_ratio_outDeg_bound_proof d hd p hp1 hp2 α hα μ G O hG hRatio

theorem theorem1_single_source_equal_mass_deg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsSingleSource μ → IsGlobalMinimizer G μ p → μ O = 0 → HasEqualOutMasses G O →
      (G.deg O : ℝ) ≤
        1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p))) ∧
    BddAbove (achievedEqualMassDegrees d p) ∧
    (maxEqualMassBranchingDeg d p : ℝ) ≤
      1 + (Real.sqrt (2 * Real.pi * (d : ℝ)) / (2 : ℝ) ^ p) ^ (1 / (1 - p)) :=
  theorem1_single_source_equal_mass_deg_bound_proof d hd p hp1 hp2

theorem theorem1_general_deg_bound (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    let B : ℝ := 2 * (dyadicClasses d p : ℝ) * (24 + 4 * Real.log (d : ℝ)) *
      (2 * Real.pi) ^ ((2 * p - 1) / (2 * (1 - p))) * (d : ℝ) ^ (1 / (2 * (1 - p)))
    (∀ (μ : Rn d →₀ ℝ) (G : GSNetwork d) (O : Rn d),
      IsLocallyOptimal G μ p → (G.deg O : ℝ) ≤ B) ∧
    BddAbove (achievedBranchingDegrees d p) ∧
    (maxBranchingDeg d p : ℝ) ≤ B :=
  theorem1_general_deg_bound_proof d hd p hp1 hp2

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
          c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxBranchingDeg d p : ℝ) :=
  theorem2_global_lower_bound_proof p hp1 hp2

theorem corollary3_exact_growth_exponent (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    Filter.Tendsto (fun d : ℕ => Real.log (maxBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    Filter.Tendsto (fun d : ℕ => Real.log (maxEqualMassBranchingDeg d p : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds (1 / (2 * (1 - p)))) ∧
    (∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      c * (d : ℝ) ^ (1 / (2 * (1 - p))) ≤ (maxEqualMassBranchingDeg d p : ℝ) ∧
      (maxEqualMassBranchingDeg d p : ℝ) ≤ C * (d : ℝ) ^ (1 / (2 * (1 - p)))) :=
  corollary3_exact_growth_exponent_proof p hp1 hp2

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
      2 * d - 1 ≤ maxBranchingDeg d p :=
  proposition4_cross_polytope_star_proof d hd p hp1 hp2 hcond

theorem proposition4_thresholds :
    (∀ d : ℕ, 4 ≤ d → ∃ p₀ : ℝ, 1 / 2 < p₀ ∧ p₀ < 1 ∧
      ∀ p : ℝ, p₀ < p → p < 1 →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) ∧
    (∀ p : ℝ, 1 / 2 < p → p < 1 → ∃ d₁ : ℕ, 4 ≤ d₁ ∧
      ∀ d : ℕ, d₁ ≤ d →
        2 * d - 1 ≤ maxEqualMassBranchingDeg d p ∧ 2 * d - 1 ≤ maxBranchingDeg d p) :=
  proposition4_thresholds_proof

end GilbertSteiner
