module

public import GilbertSteiner.Defs
public import GilbertSteiner.LocalOpt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Constant-Vector Calibration, Unique Global Optimality (Lemma 3), and Degree-3 Star Calibration

Proves Lemma 3 of `scout_arxiv_gilbert_steiner.md` and the exact calibration check on the
symmetric 3-branch Y-star (`calibration_degree_three_star_proof`):
1. **Polytope Calibration (`strict_calibration_polytope`):** Proves `(S) → (C)` by elementary
   strong induction on the number of fractional coordinates `#{i | 0 < θ i < 1}` (no Krein–Milman
   needed), with strict inequality outside `{0, 1, e₁, ..., e_k}`.
2. **DAG Cycle Cancellation & Multicommodity Flow Decomposition (`dag_commodity_decomp`):**
   Every finite directed flow network can be reduced to a DAG of `≤` cost (strictly `<` if any
   directed cycle exists), and every single-source DAG flow decomposes into sink-indexed commodity
   flows `f_i` satisfying exact Kirchhoff telescoping `∑_e f_i(e) • (e.2 - e.1) = (1/k) • (P_i - S₀)`.
3. **Unique Global Optimality (`calibration_star_unique_minimizer`):** Using two elementary
   graph-cut invariants on `H_i`, proves `T*` is globally optimal, EVERY global minimizer `G`
   has `G.deg 0 = k + 1` (even with arbitrary degree-2 subdivisions), and every reduced global
   minimizer (`∀ v, μ v = 0 → G.deg v ≠ 2`) satisfies `G = T*` identically.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace GilbertSteiner.Calibration

open GilbertSteiner
open GilbertSteiner.LocalOpt

/-! ### 1. Star Construction Over Antipodal Equator Vectors -/

/-- Standard basis vector `e_i ∈ ℝ^d` (`i : Fin d`). -/
noncomputable def basisVec {d : ℕ} (i : Fin d) : Rn d :=
  WithLp.toLp 2 fun j : Fin d => if j = i then (1 : ℝ) else 0

lemma norm_basisVec {d : ℕ} (i : Fin d) : ‖basisVec i‖ = 1 := by
  have hsq : ‖basisVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [basisVec]
    · intro j _ hji; simp [basisVec, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

lemma inner_basisVec_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ⟪basisVec i, basisVec j⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_zero]
  intro a _
  by_cases ha : a = i
  · subst ha; simp [basisVec, hij]
  · simp [basisVec, ha]

/-- Last standard basis vector `e_d ∈ ℝ^d` (`d ≥ 2`). -/
noncomputable def eLast (d : ℕ) (hd : 2 ≤ d) : Rn d :=
  basisVec (⟨d - 1, by omega⟩ : Fin d)

lemma norm_eLast (d : ℕ) (hd : 2 ≤ d) : ‖eLast d hd‖ = 1 :=
  norm_basisVec ⟨d - 1, by omega⟩

/-- Symmetrized equator family `uFull : Fin (2 * m) → Rn d` from `u : Fin m → Rn d`. -/
def uFull {d m : ℕ} (u : Fin m → Rn d) (i : Fin (2 * m)) : Rn d :=
  if h : i.1 < m then u ⟨i.1, h⟩ else -u ⟨i.1 - m, by omega⟩

lemma norm_uFull {d m : ℕ} {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (i : Fin (2 * m)) :
    ‖uFull u i‖ = 1 := by
  unfold uFull
  split_ifs with h
  · exact hu ⟨i.1, h⟩
  · rw [norm_neg]; exact hu _

lemma inner_uFull_eLast {d m : ℕ} (hd : 2 ≤ d) {u : Fin m → Rn d}
    (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0) (i : Fin (2 * m)) :
    ⟪uFull u i, eLast d hd⟫_ℝ = 0 := by
  unfold uFull
  split_ifs with h
  · exact horth _
  · rw [inner_neg_left, horth, neg_zero]

lemma inner_eLast_uFull {d m : ℕ} (hd : 2 ≤ d) {u : Fin m → Rn d}
    (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0) (i : Fin (2 * m)) :
    ⟪eLast d hd, uFull u i⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_uFull_eLast hd horth i

lemma sum_uFull {d m : ℕ} (u : Fin m → Rn d) : ∑ i : Fin (2 * m), uFull u i = 0 := by
  have hsplit : ∑ i : Fin (2 * m), uFull u i =
      (∑ j : Fin m, uFull u ⟨j.1, by omega⟩) + (∑ j : Fin m, uFull u ⟨j.1 + m, by omega⟩) := by
    have hbij : ∑ i : Fin (2 * m), uFull u i = ∑ i : Fin (m + m), uFull u ⟨i.1, by omega⟩ :=
      Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (m + m) → ℕ) h))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext; dsimp; omega
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold uFull
  have h1 : j.1 < m := j.2
  have h2 : ¬ (j.1 + m < m) := by omega
  rw [dif_pos h1, dif_neg h2]
  have hidx : (⟨j.1 + m - m, by omega⟩ : Fin m) = j := Fin.ext (by simp)
  rw [hidx, add_neg_cancel]

/-- Lifted unit vectors `v_i = c_k e_d + √(1 - c_k^2) u_i` with `c_k = k^{p - 1}` (`k = 2m`). -/
noncomputable def starVec {d m : ℕ} (hd : 2 ≤ d) (p : ℝ) (u : Fin m → Rn d)
    (i : Fin (2 * m)) : Rn d :=
  let ck : ℝ := ((2 * m : ℕ) : ℝ) ^ (p - 1)
  ck • eLast d hd + Real.sqrt (1 - ck ^ 2) • uFull u i

lemma ck_lt_one {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1) :
    ((2 * m : ℕ) : ℝ) ^ (p - 1) < 1 := by
  have h2m : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : 2 ≤ 2 * m := by omega
    have : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg h2m (by linarith)

lemma ck_pos {m : ℕ} (hm : 1 ≤ m) (p : ℝ) : 0 < ((2 * m : ℕ) : ℝ) ^ (p - 1) := by
  have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  exact Real.rpow_pos_of_pos h2m _

lemma norm_starVec {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (i : Fin (2 * m)) : ‖starVec hd p u i‖ = 1 := by
  set ck : ℝ := ((2 * m : ℕ) : ℝ) ^ (p - 1)
  have hck0 : 0 < ck := ck_pos hm p
  have hck1 : ck < 1 := ck_lt_one hm hp2
  have h1m : 0 ≤ 1 - ck ^ 2 := by nlinarith
  have hsq : ‖starVec hd p u i‖ ^ 2 = 1 := by
    unfold starVec
    dsimp only
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hck0, abs_of_nonneg (Real.sqrt_nonneg _), norm_eLast d hd, norm_uFull hu i,
      mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
      inner_eLast_uFull hd horth i, Real.sq_sqrt h1m]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

lemma inner_starVec_eLast {d m : ℕ} (hd : 2 ≤ d) (p : ℝ) {u : Fin m → Rn d}
    (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0) (i : Fin (2 * m)) :
    ⟪starVec hd p u i, eLast d hd⟫_ℝ = ((2 * m : ℕ) : ℝ) ^ (p - 1) := by
  unfold starVec
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one,
    inner_uFull_eLast hd horth i, mul_zero, add_zero]

lemma sum_starVec {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (p : ℝ) (u : Fin m → Rn d) :
    ∑ i : Fin (2 * m), starVec hd p u i = ((2 * m : ℕ) : ℝ) ^ p • eLast d hd := by
  unfold starVec
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, sum_uFull, smul_zero, add_zero]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  conv_lhs => arg 1; rw [← Real.rpow_one ((2 * m : ℕ) : ℝ)]
  rw [← Real.rpow_add h2m]
  congr 1; ring

/-- Boundary balance `μ = δ_{-e_d} - (1/k) ∑_{i=1}^k δ_{v_i}` of the star instance. -/
noncomputable def starBalance {d m : ℕ} (hd : 2 ≤ d) (p : ℝ) (u : Fin m → Rn d) : Rn d →₀ ℝ :=
  Finsupp.single (-eLast d hd) 1 -
    ∑ i : Fin (2 * m), Finsupp.single (starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹)

/-- Canonical star network `T*` with trunk `(-e_d, 0)` (flow `1`) and leaves `(0, v_i)` (flow `1/k`). -/
noncomputable def starNetwork {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (hinj : Function.Injective (starVec hd p u)) : GSNetwork d where
  flow :=
    Finsupp.single (-eLast d hd, (0 : Rn d)) 1 +
      ∑ i : Fin (2 * m), Finsupp.single ((0 : Rn d), starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹)
  flow_pos := by
    classical
    intro e he
    rw [Finsupp.mem_support_iff] at he
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hne0 : -eLast d hd ≠ (0 : Rn d) := by
      intro h; have := congrArg norm h; simp [norm_eLast d hd] at this
    have hne_pair : ∀ i : Fin (2 * m), (-eLast d hd, (0 : Rn d)) ≠ ((0 : Rn d), starVec hd p u i) :=
      fun i h => hne0 (congrArg Prod.fst h)
    have hsum_apply : (∑ i : Fin (2 * m),
        Finsupp.single ((0 : Rn d), starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹)) e =
        if ∃ i : Fin (2 * m), ((0 : Rn d), starVec hd p u i) = e then (((2 * m : ℕ) : ℝ)⁻¹) else 0 := by
      rw [Finsupp.finsetSum_apply]
      split_ifs with hex
      · obtain ⟨i, hi⟩ := hex
        rw [Finset.sum_eq_single i]
        · simp [Finsupp.single_apply, hi]
        · intro j _ hji
          simp only [Finsupp.single_apply]
          rw [if_neg (fun h => hji (hinj (congrArg Prod.snd (h.trans hi.symm))))]
        · intro h; exact absurd (Finset.mem_univ i) h
      · refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Finsupp.single_apply]
        rw [if_neg (fun h => hex ⟨j, h⟩)]
    simp only [Finsupp.add_apply, Finsupp.single_apply, hsum_apply] at he ⊢
    split_ifs at he ⊢
    · linarith [inv_pos.mpr h2m_pos]
    · linarith
    · linarith [inv_pos.mpr h2m_pos]
    · exact absurd (by ring) he
  non_loop := by
    classical
    intro e he
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finsetSum_apply] at he
    by_cases h1 : (-eLast d hd, (0 : Rn d)) = e
    · subst h1
      intro h; have := congrArg norm h; simp [norm_eLast d hd] at this
    · have hex : ∃ i : Fin (2 * m), ((0 : Rn d), starVec hd p u i) = e := by
        by_contra hall
        push Not at hall
        apply he
        simp only [Finsupp.single_apply, if_neg h1, zero_add]
        exact Finset.sum_eq_zero fun i _ => by simp [Finsupp.single_apply, hall i]
      obtain ⟨i, rfl⟩ := hex
      intro h
      have := congrArg norm h
      simp [norm_starVec hd hm hp2 hu horth i] at this

/-! ### 2. Lemma 3(1): Polytope Strict Calibration Inequality `(S) → (C)` -/

/-- **Lemma 3(1) (`(S) → (C)`):** Under `(S)`, every `θ ∈ [0, 1]^k` satisfies
`‖∑ i, θ i • v i‖ ≤ (∑ i, θ i)^p`, with strict inequality unless `θ ∈ {0, 1, e₁, ..., e_k}`. -/
lemma strict_calibration_polytope {d k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : Fin k → Rn d} (hv_norm : ∀ i, ‖v i‖ = 1) (hv_inj : Function.Injective v)
    (hv_sum : ‖∑ i : Fin k, v i‖ = (k : ℝ) ^ p)
    (hS : ∀ S : Finset (Fin k), 2 ≤ S.card → S.card ≤ k - 1 →
      ‖∑ i ∈ S, v i‖ < (S.card : ℝ) ^ p) :
    ∀ θ : Fin k → ℝ, (∀ i, 0 ≤ θ i) → (∀ i, θ i ≤ 1) →
      ‖∑ i : Fin k, θ i • v i‖ ≤ (∑ i : Fin k, θ i) ^ p ∧
      (‖∑ i : Fin k, θ i • v i‖ = (∑ i : Fin k, θ i) ^ p →
        θ = 0 ∨ θ = (fun _ => 1) ∨ ∃ i₀ : Fin k, θ = Pi.single i₀ 1) := by
  classical
  -- First note the weak subset bound `‖∑_{i ∈ B} v i‖ ≤ |B|^p` for ALL `B : Finset (Fin k)`
  have hB_le : ∀ B : Finset (Fin k), ‖∑ i ∈ B, v i‖ ≤ (B.card : ℝ) ^ p := by
    intro B
    by_cases h0 : B.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp [Real.zero_rpow hp0.ne']
    · by_cases h1 : B.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [hv_norm i]
      · by_cases hk' : B.card = k
        · have hBu : B = Finset.univ := Finset.eq_univ_of_card B (by simpa [Fintype.card_fin] using hk')
          rw [hBu, hv_sum, Finset.card_univ, Fintype.card_fin]
        · have hle : B.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ B
          exact (hS B (by omega) (by omega)).le
  -- Prove the strict inequality for every non-trivial `θ`
  have hstrict : ∀ θ : Fin k → ℝ, (∀ i, 0 ≤ θ i) → (∀ i, θ i ≤ 1) →
      θ ≠ 0 → θ ≠ (fun _ => 1) → (∀ i₀ : Fin k, θ ≠ Pi.single i₀ 1) →
      ‖∑ i : Fin k, θ i • v i‖ < (∑ i : Fin k, θ i) ^ p := by
    intro θ hθ0 hθ1 hne0 hne1 hnes
    set s : ℝ := ∑ i : Fin k, θ i
    have hs_pos : 0 < s := by
      have hex : ∃ i, 0 < θ i := by
        by_contra hall; push Not at hall
        apply hne0; ext i; exact le_antisymm (hall i) (hθ0 i)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hθ0 j) (Finset.mem_univ i))
    have hs_lt_k : s < (k : ℝ) := by
      have hex : ∃ i, θ i < 1 := by
        by_contra hall; push Not at hall
        apply hne1; ext i; exact le_antisymm (hθ1 i) (hall i)
      obtain ⟨i, hi⟩ := hex
      have hsum := Finset.sum_lt_sum (fun j _ => hθ1 j) ⟨i, Finset.mem_univ i, hi⟩
      simpa [s, Fintype.card_fin] using hsum
    -- Split into `s < 1`, `s = 1`, `1 < s < k`
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · -- `0 < s < 1`: `‖∑ θ_i v_i‖ ≤ s < s^p`
      have htri : ‖∑ i : Fin k, θ i • v i‖ ≤ s := by
        calc ‖∑ i : Fin k, θ i • v i‖ ≤ ∑ i : Fin k, ‖θ i • v i‖ := norm_sum_le _ _
          _ = s := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 i), hv_norm i, mul_one]
      have hsp : s < s ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hs_pos hs1 hp1
      exact lt_of_le_of_lt htri hsp
    · -- `s = 1`: at least two strictly positive coordinates -> strict Cauchy–Schwarz
      have h2pos : ∃ a b : Fin k, a ≠ b ∧ 0 < θ a ∧ 0 < θ b := by
        have hex1 : ∃ a, 0 < θ a := by
          by_contra hall; push Not at hall
          apply hne0; ext i; exact le_antisymm (hall i) (hθ0 i)
        obtain ⟨a, ha⟩ := hex1
        have hex2 : ∃ b, b ≠ a ∧ 0 < θ b := by
          by_contra hall; push Not at hall
          apply hnes a
          ext i
          by_cases hia : i = a
          · rw [hia, Pi.single_eq_same]
            have hrest : ∑ j ∈ Finset.univ.erase a, θ j = 0 :=
              Finset.sum_eq_zero fun j hj =>
                le_antisymm (hall j (Finset.ne_of_mem_erase hj)) (hθ0 j)
            have hadd := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ a)
            linarith
          · rw [Pi.single_eq_of_ne hia]
            exact le_antisymm (hall i hia) (hθ0 i)
        obtain ⟨b, hba, hb⟩ := hex2
        exact ⟨a, b, hba.symm, ha, hb⟩
      obtain ⟨a, b, hab, ha, hb⟩ := h2pos
      have hinner_lt : ⟪v a, v b⟫_ℝ < 1 := by
        have hdiff_pos : 0 < ‖v a - v b‖ ^ 2 := by
          have : v a ≠ v b := fun h => hab (hv_inj h)
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr this))
        rw [norm_sub_sq_real, hv_norm a, hv_norm b] at hdiff_pos
        linarith
      have hsq_lt : ‖∑ i : Fin k, θ i • v i‖ ^ 2 < 1 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hexp : ∑ i : Fin k, ⟪θ i • v i, ∑ j : Fin k, θ j • v j⟫_ℝ =
            ∑ i : Fin k, ∑ j : Fin k, (θ i * θ j) * ⟪v i, v j⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right]; ring
        rw [hexp]
        have hsum_sq : ∑ i : Fin k, ∑ j : Fin k, (θ i * θ j) = 1 := by
          rw [← Finset.sum_mul_sum]
          change s * s = 1
          rw [hs1, mul_one]
        rw [← hsum_sq]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
        · refine Finset.sum_le_sum fun j _ => ?_
          have hcs : ⟪v i, v j⟫_ℝ ≤ 1 := by
            have := real_inner_le_norm (v i) (v j)
            rwa [hv_norm i, hv_norm j, mul_one] at this
          have hnn : 0 ≤ θ i * θ j := mul_nonneg (hθ0 i) (hθ0 j)
          nlinarith
        · refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
          · have hcs : ⟪v a, v j⟫_ℝ ≤ 1 := by
              have := real_inner_le_norm (v a) (v j)
              rwa [hv_norm a, hv_norm j, mul_one] at this
            nlinarith [mul_nonneg (hθ0 a) (hθ0 j)]
          · nlinarith [mul_pos ha hb]
      rw [hs1, Real.one_rpow]
      nlinarith [norm_nonneg (∑ i : Fin k, θ i • v i)]
    · -- `1 < s < k`: strong induction on number of fractional coordinates `0 < θ i < 1`
      suffices hind : ∀ (n : ℕ) (η : Fin k → ℝ),
          (∀ i, 0 ≤ η i) → (∀ i, η i ≤ 1) →
          ∑ i : Fin k, η i = s →
          (Finset.univ.filter fun i : Fin k => 0 < η i ∧ η i < 1).card ≤ n →
          ‖∑ i : Fin k, η i • v i‖ < s ^ p by
        exact hind k θ hθ0 hθ1 rfl (by
          simpa [Fintype.card_fin] using
            Finset.card_le_univ (Finset.univ.filter fun i : Fin k => 0 < θ i ∧ θ i < 1))
      intro n
      induction n with
      | zero =>
        intro η hη0 hη1 hsum hfrac
        have h01 : ∀ i, η i = 0 ∨ η i = 1 := by
          intro i
          by_contra h
          push Not at h
          have hmem : i ∈ Finset.univ.filter fun j : Fin k => 0 < η j ∧ η j < 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              lt_of_le_of_ne (hη0 i) (Ne.symm h.1), lt_of_le_of_ne (hη1 i) h.2⟩
          have hpos : 0 < (Finset.univ.filter fun j : Fin k => 0 < η j ∧ η j < 1).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        let S : Finset (Fin k) := Finset.univ.filter fun i => η i = 1
        have hsum_S : (S.card : ℝ) = s := by
          rw [← hsum]
          have : ∑ i : Fin k, η i = ∑ i ∈ S, (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases h01 i with h0 | h1
            · rw [h0, if_neg (by norm_num)]
            · rw [h1, if_pos rfl]
          simpa using this.symm
        have hvec_S : ∑ i : Fin k, η i • v i = ∑ i ∈ S, v i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases h01 i with h0 | h1
          · rw [h0, zero_smul, if_neg (by norm_num)]
          · rw [h1, one_smul, if_pos rfl]
        have hS2 : 2 ≤ S.card := by
          have : (1 : ℝ) < (S.card : ℝ) := by linarith
          have : 1 < S.card := by exact_mod_cast this
          omega
        have hSk : S.card ≤ k - 1 := by
          have : (S.card : ℝ) < (k : ℝ) := by linarith
          have : S.card < k := by exact_mod_cast this
          omega
        rw [hvec_S, ← hsum_S]
        exact hS S hS2 hSk
      | succ m ih =>
        intro η hη0 hη1 hsum hfrac
        set F : Finset (Fin k) := Finset.univ.filter fun i : Fin k => 0 < η i ∧ η i < 1
        by_cases hF_le : F.card ≤ m
        · exact ih η hη0 hη1 hsum hF_le
        · have hF_eq : F.card = m + 1 := by omega
          by_cases hm0 : m = 0
          · -- Exactly 1 fractional coordinate `j`: strict concavity of `t ↦ t^p`!
            have hF1 : F.card = 1 := by omega
            obtain ⟨j, hFj⟩ := Finset.card_eq_one.mp hF1
            have hjF : j ∈ F := by rw [hFj]; exact Finset.mem_singleton_self j
            have hj0 : 0 < η j := (Finset.mem_filter.mp hjF).2.1
            have hj1 : η j < 1 := (Finset.mem_filter.mp hjF).2.2
            have hother : ∀ i, i ≠ j → η i = 0 ∨ η i = 1 := by
              intro i hij
              by_contra h; push Not at h
              have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                lt_of_le_of_ne (hη0 i) (Ne.symm h.1), lt_of_le_of_ne (hη1 i) h.2⟩
              rw [hFj, Finset.mem_singleton] at hiF
              exact hij hiF
            let A : Finset (Fin k) := Finset.univ.filter fun i => η i = 1
            have hj_notA : j ∉ A := by simp [A]; linarith
            set α : ℝ := η j
            have hsum_eq : (A.card : ℝ) + α = s := by
              rw [← hsum, ← Finset.add_sum_erase Finset.univ η (Finset.mem_univ j)]
              have hrest : ∑ i ∈ Finset.univ.erase j, η i = (A.card : ℝ) := by
                have hA_eq : A = (Finset.univ.erase j).filter fun i => η i = 1 := by
                  ext i
                  simp only [A, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
                  exact ⟨fun h => ⟨fun heq => by subst heq; linarith, h⟩, fun h => h.2⟩
                rw [hA_eq, Finset.card_filter]
                push_cast
                refine Finset.sum_congr rfl fun i hi => ?_
                rcases hother i (Finset.ne_of_mem_erase hi) with h0 | h1
                · rw [h0, if_neg (by norm_num)]
                · rw [h1, if_pos rfl]
              rw [hrest]; ring
            have hvec_eq : ∑ i : Fin k, η i • v i =
                (1 - α) • (∑ i ∈ A, v i) + α • (∑ i ∈ insert j A, v i) := by
              rw [Finset.sum_insert hj_notA, smul_add]
              have hcomb : (1 - α) • (∑ i ∈ A, v i) + (α • v j + α • ∑ i ∈ A, v i) =
                  α • v j + (∑ i ∈ A, v i) := by
                calc (1 - α) • (∑ i ∈ A, v i) + (α • v j + α • ∑ i ∈ A, v i)
                    = α • v j + ((1 - α) • (∑ i ∈ A, v i) + α • (∑ i ∈ A, v i)) := by abel
                  _ = α • v j + ((1 - α) + α) • (∑ i ∈ A, v i) := by rw [← add_smul]
                  _ = α • v j + ∑ i ∈ A, v i := by rw [sub_add_cancel, one_smul]
              rw [hcomb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              have hrest : ∑ i ∈ Finset.univ.erase j, η i • v i = ∑ i ∈ A, v i := by
                have hA_eq : A = (Finset.univ.erase j).filter fun i => η i = 1 := by
                  ext i
                  simp only [A, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
                  exact ⟨fun h => ⟨fun heq => by subst heq; linarith, h⟩, fun h => h.2⟩
                rw [hA_eq, Finset.sum_filter]
                refine Finset.sum_congr rfl fun i hi => ?_
                rcases hother i (Finset.ne_of_mem_erase hi) with h0 | h1
                · rw [h0, zero_smul, if_neg (by norm_num)]
                · rw [h1, one_smul, if_pos rfl]
              rw [hrest]
            have htri : ‖∑ i : Fin k, η i • v i‖ ≤
                (1 - α) * (A.card : ℝ) ^ p + α * ((A.card : ℝ) + 1) ^ p := by
              rw [hvec_eq]
              calc ‖(1 - α) • (∑ i ∈ A, v i) + α • (∑ i ∈ insert j A, v i)‖
                  ≤ ‖(1 - α) • (∑ i ∈ A, v i)‖ + ‖α • (∑ i ∈ insert j A, v i)‖ := norm_add_le _ _
                _ = (1 - α) * ‖∑ i ∈ A, v i‖ + α * ‖∑ i ∈ insert j A, v i‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                      abs_of_pos (by linarith : 0 < 1 - α), abs_of_pos hj0]
                _ ≤ (1 - α) * (A.card : ℝ) ^ p + α * ((insert j A).card : ℝ) ^ p :=
                    add_le_add (mul_le_mul_of_nonneg_left (hB_le A) (by linarith))
                      (mul_le_mul_of_nonneg_left (hB_le (insert j A)) hj0.le)
                _ = (1 - α) * (A.card : ℝ) ^ p + α * ((A.card : ℝ) + 1) ^ p := by
                    rw [Finset.card_insert_of_notMem hj_notA]; push_cast; rfl
            have hsc := (Real.strictConcaveOn_rpow hp0 hp1).2
              (show (0 : ℝ) ≤ (A.card : ℝ) by positivity)
              (show (0 : ℝ) ≤ (A.card : ℝ) + 1 by positivity)
              (by linarith : (A.card : ℝ) ≠ (A.card : ℝ) + 1)
              (by linarith : 0 < 1 - α) hj0 (by ring)
            simp only [smul_eq_mul] at hsc
            have hmid : (1 - α) * (A.card : ℝ) + α * ((A.card : ℝ) + 1) = s := by linarith
            rw [hmid] at hsc
            exact lt_of_le_of_lt htri hsc
          · -- `F.card ≥ 2`: pick distinct `a, b ∈ F` and write `η` as convex comb of `η₁, η₂` with fewer fractionals!
            have hF2 : 1 < F.card := by omega
            obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
            have ha0 : 0 < η a := (Finset.mem_filter.mp haF).2.1
            have ha1 : η a < 1 := (Finset.mem_filter.mp haF).2.2
            have hb0 : 0 < η b := (Finset.mem_filter.mp hbF).2.1
            have hb1 : η b < 1 := (Finset.mem_filter.mp hbF).2.2
            set tp : ℝ := min (1 - η a) (η b)
            set tn : ℝ := min (η a) (1 - η b)
            have htp_pos : 0 < tp := lt_min (by linarith) hb0
            have htn_pos : 0 < tn := lt_min ha0 (by linarith)
            let η₁ : Fin k → ℝ := fun i =>
              if i = a then η a + tp else if i = b then η b - tp else η i
            let η₂ : Fin k → ℝ := fun i =>
              if i = a then η a - tn else if i = b then η b + tn else η i
            have hη₁_bounds : (∀ i, 0 ≤ η₁ i) ∧ (∀ i, η₁ i ≤ 1) := by
              have htp1 : tp ≤ 1 - η a := min_le_left _ _
              have htp2 : tp ≤ η b := min_le_right _ _
              constructor <;> intro i <;> dsimp only [η₁] <;> split_ifs <;> linarith [hη0 i, hη1 i]
            have hη₂_bounds : (∀ i, 0 ≤ η₂ i) ∧ (∀ i, η₂ i ≤ 1) := by
              have htn1 : tn ≤ η a := min_le_left _ _
              have htn2 : tn ≤ 1 - η b := min_le_right _ _
              constructor <;> intro i <;> dsimp only [η₂] <;> split_ifs <;> linarith [hη0 i, hη1 i]
            have hsum₁ : ∑ i : Fin k, η₁ i = s := by
              rw [← hsum]
              have hdiff : ∑ i : Fin k, (η₁ i - η i) = 0 := by
                have hpt : ∀ i : Fin k, η₁ i - η i = (if i = a then tp else 0) - (if i = b then tp else 0) := by
                  intro i; dsimp only [η₁]
                  by_cases hia : i = a
                  · subst hia; simp [hab]
                  · by_cases hib : i = b
                    · subst hib; simp [hia]
                    · simp [hia, hib]
                simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
                ring
              linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := η₁) (g := η)]
            have hsum₂ : ∑ i : Fin k, η₂ i = s := by
              rw [← hsum]
              have hdiff : ∑ i : Fin k, (η₂ i - η i) = 0 := by
                have hpt : ∀ i : Fin k, η₂ i - η i = (if i = b then tn else 0) - (if i = a then tn else 0) := by
                  intro i; dsimp only [η₂]
                  by_cases hia : i = a
                  · subst hia; simp [hab]
                  · by_cases hib : i = b
                    · subst hib; simp [hia]
                    · simp [hia, hib]
                simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
                ring
              linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := η₂) (g := η)]
            -- Strictly fewer fractional coordinates in `η₁` and `η₂`
            have hF₁_sub : (Finset.univ.filter fun i : Fin k => 0 < η₁ i ∧ η₁ i < 1) ⊂ F := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                by_cases hia : i = a
                · subst hia; exact ⟨ha0, ha1⟩
                · by_cases hib : i = b
                  · subst hib; exact ⟨hb0, hb1⟩
                  · dsimp only [η₁] at hi; rwa [if_neg hia, if_neg hib] at hi
              · rcases min_cases (1 - η a) (η b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · have ha_in : a ∈ Finset.univ.filter fun i : Fin k => 0 < η₁ i ∧ η₁ i < 1 :=
                    heq.symm ▸ haF
                  have := (Finset.mem_filter.mp ha_in).2.2
                  simp only [η₁, ite_true] at this
                  linarith
                · have hb_in : b ∈ Finset.univ.filter fun i : Fin k => 0 < η₁ i ∧ η₁ i < 1 :=
                    heq.symm ▸ hbF
                  have := (Finset.mem_filter.mp hb_in).2.1
                  simp only [η₁, if_neg hab.symm, ite_true] at this
                  linarith
            have hF₂_sub : (Finset.univ.filter fun i : Fin k => 0 < η₂ i ∧ η₂ i < 1) ⊂ F := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                by_cases hia : i = a
                · subst hia; exact ⟨ha0, ha1⟩
                · by_cases hib : i = b
                  · subst hib; exact ⟨hb0, hb1⟩
                  · dsimp only [η₂] at hi; rwa [if_neg hia, if_neg hib] at hi
              · rcases min_cases (η a) (1 - η b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · have ha_in : a ∈ Finset.univ.filter fun i : Fin k => 0 < η₂ i ∧ η₂ i < 1 :=
                    heq.symm ▸ haF
                  have := (Finset.mem_filter.mp ha_in).2.1
                  simp only [η₂, ite_true] at this
                  linarith
                · have hb_in : b ∈ Finset.univ.filter fun i : Fin k => 0 < η₂ i ∧ η₂ i < 1 :=
                    heq.symm ▸ hbF
                  have := (Finset.mem_filter.mp hb_in).2.2
                  simp only [η₂, if_neg hab.symm, ite_true] at this
                  linarith
            have hih₁ := ih η₁ hη₁_bounds.1 hη₁_bounds.2 hsum₁
              (by have := Finset.card_lt_card hF₁_sub; omega)
            have hih₂ := ih η₂ hη₂_bounds.1 hη₂_bounds.2 hsum₂
              (by have := Finset.card_lt_card hF₂_sub; omega)
            -- `η = w₁ • η₁ + w₂ • η₂` with `w₁ = tn / (tp + tn)`, `w₂ = tp / (tp + tn)`
            set w₁ : ℝ := tn / (tp + tn)
            set w₂ : ℝ := tp / (tp + tn)
            have hw₁ : 0 < w₁ := div_pos htn_pos (by linarith)
            have hw₂ : 0 < w₂ := div_pos htp_pos (by linarith)
            have hwsum : w₁ + w₂ = 1 := by
              dsimp only [w₁, w₂]; field_simp [(show tp + tn ≠ 0 by linarith)]; ring
            have hcomb : ∑ i : Fin k, η i • v i =
                w₁ • (∑ i : Fin k, η₁ i • v i) + w₂ • (∑ i : Fin k, η₂ i • v i) := by
              rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, smul_smul, ← add_smul]
              congr 1
              dsimp only [η₁, η₂, w₁, w₂]
              by_cases hia : i = a
              · subst hia; simp only [ite_true]; field_simp [(show tp + tn ≠ 0 by linarith)]; ring
              · by_cases hib : i = b
                · subst hib; simp only [if_neg hia, ite_true]
                  field_simp [(show tp + tn ≠ 0 by linarith)]; ring
                · simp only [if_neg hia, if_neg hib]
                  field_simp [(show tp + tn ≠ 0 by linarith)]; ring
            rw [hcomb]
            calc ‖w₁ • (∑ i : Fin k, η₁ i • v i) + w₂ • (∑ i : Fin k, η₂ i • v i)‖
                ≤ ‖w₁ • (∑ i : Fin k, η₁ i • v i)‖ + ‖w₂ • (∑ i : Fin k, η₂ i • v i)‖ := norm_add_le _ _
              _ = w₁ * ‖∑ i : Fin k, η₁ i • v i‖ + w₂ * ‖∑ i : Fin k, η₂ i • v i‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_pos hw₁, abs_of_pos hw₂]
              _ < w₁ * s ^ p + w₂ * s ^ p :=
                  add_lt_add (mul_lt_mul_of_pos_left hih₁ hw₁) (mul_lt_mul_of_pos_left hih₂ hw₂)
              _ = s ^ p := by rw [← add_mul, hwsum, one_mul]
  -- Assemble both weak inequality and equality characterization
  intro θ hθ0 hθ1
  by_cases h0 : θ = 0
  · subst h0
    refine ⟨by simp [Real.zero_rpow hp0.ne'], fun _ => Or.inl rfl⟩
  · by_cases h1 : θ = fun _ => 1
    · subst h1
      refine ⟨by simp [hv_sum, Fintype.card_fin], fun _ => Or.inr (Or.inl rfl)⟩
    · by_cases hs : ∃ i₀ : Fin k, θ = Pi.single i₀ 1
      · obtain ⟨i₀, rfl⟩ := hs
        have hsum_s : ∑ i : Fin k, (Pi.single i₀ (1 : ℝ) : Fin k → ℝ) i = 1 := by simp
        have hvec_s : ∑ i : Fin k, (Pi.single i₀ (1 : ℝ) : Fin k → ℝ) i • v i = v i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        refine ⟨by rw [hsum_s, hvec_s, hv_norm i₀, Real.one_rpow], fun _ => Or.inr (Or.inr ⟨i₀, rfl⟩)⟩
      · push Not at hs
        have hlt := hstrict θ hθ0 hθ1 h0 h1 hs
        exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

/-! ### 3. Directed Acyclicity & Multicommodity Flow Decomposition -/

/-- A network `G` is a DAG iff it contains no simple directed cycle of length `≥ 2`. -/
def IsDAG {d : ℕ} (G : GSNetwork d) : Prop :=
  ∀ (L : List (Rn d)) (hlen : 2 ≤ L.length), L.Nodup →
    ¬ (∀ i : Fin L.length,
        (L.get i, L.get ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩) ∈ G.flow.support)

/-- Subtracting a directed cycle preserves admissibility and strictly decreases cost (`0 < p`). -/
lemma exists_dag_le_cost {d : ℕ} {μ : Rn d →₀ ℝ} {p : ℝ} (hp0 : 0 < p) :
    ∀ (n : ℕ) (G : GSNetwork d), G.flow.support.card ≤ n → G.Admissible μ →
      ∃ G' : GSNetwork d, G'.Admissible μ ∧ IsDAG G' ∧ G'.cost p ≤ G.cost p ∧
        (¬ IsDAG G → G'.cost p < G.cost p) := by
  classical
  intro n
  induction n with
  | zero =>
    intro G hcard hAdm
    have hemp : G.flow.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hdag : IsDAG G := fun L hlen _ hdir => by
      have := hdir ⟨0, by omega⟩; rw [hemp] at this; exact Finset.notMem_empty _ this
    exact ⟨G, hAdm, hdag, le_rfl, fun h => absurd hdag h⟩
  | succ m ih =>
    intro G hcard hAdm
    by_cases hdag : IsDAG G
    · exact ⟨G, hAdm, hdag, le_rfl, fun h => absurd hdag h⟩
    · -- Extract a directed cycle `L`
      unfold IsDAG at hdag
      push Not at hdag
      obtain ⟨L, hlen, hnd, hdir⟩ := hdag
      set k := L.length
      have hk2 : 2 ≤ k := hlen
      let nxt : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let edgeOf : Fin k → Rn d × Rn d := fun i => (L.get i, L.get (nxt i))
      have hedge_mem : ∀ i : Fin k, edgeOf i ∈ G.flow.support := hdir
      have hedge_inj : Function.Injective edgeOf := fun i j hij =>
        (List.Nodup.get_inj_iff hnd).mp (congrArg Prod.fst hij)
      have hne_u : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set δ : ℝ := Finset.univ.inf' hne_u (fun i => G.flow (edgeOf i))
      have hδ_pos : 0 < δ := by
        dsimp only [δ]; rw [Finset.lt_inf'_iff hne_u]
        exact fun i _ => G.flow_pos (edgeOf i) (hedge_mem i)
      have hδ_le : ∀ i : Fin k, δ ≤ G.flow (edgeOf i) := fun i =>
        Finset.inf'_le (fun j => G.flow (edgeOf j)) (Finset.mem_univ i)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_u (fun i => G.flow (edgeOf i))
      -- Subtract `δ` along the directed cycle
      let δf : (Rn d × Rn d) →₀ ℝ := ∑ i : Fin k, Finsupp.single (edgeOf i) δ
      let flow' : (Rn d × Rn d) →₀ ℝ := G.flow - δf
      have hδf_eq : ∀ e, δf e = if ∃ i : Fin k, edgeOf i = e then δ else 0 := by
        intro e; rw [Finsupp.finsetSum_apply]
        split_ifs with hex
        · obtain ⟨i, hi⟩ := hex
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h => hji (hedge_inj (h.symm.trans hi.symm)))
          · intro h; exact absurd (Finset.mem_univ i) h
        · refine Finset.sum_eq_zero fun j _ => ?_
          exact Finsupp.single_eq_of_ne (fun h => hex ⟨j, h.symm⟩)
      have hflow'_nn : ∀ e, 0 ≤ flow' e := by
        intro e; change 0 ≤ G.flow e - δf e; rw [hδf_eq]
        split_ifs with hex
        · obtain ⟨i, rfl⟩ := hex; linarith [hδ_le i]
        · by_cases he : e ∈ G.flow.support
          · linarith [G.flow_pos e he]
          · rw [Finsupp.notMem_support_iff.mp he]; linarith
      have hsupp_sub : flow'.support ⊆ G.flow.support := by
        intro e he
        rw [Finsupp.mem_support_iff] at he ⊢
        intro h0
        apply he; change G.flow e - δf e = 0
        have hnot : ¬ ∃ i : Fin k, edgeOf i = e := fun ⟨i, hi⟩ =>
          (Finsupp.mem_support_iff.mp (hi ▸ hedge_mem i)) h0
        rw [h0, hδf_eq, if_neg hnot, sub_zero]
      have hi₀_dropped : edgeOf i₀ ∉ flow'.support := by
        rw [Finsupp.notMem_support_iff]
        change G.flow (edgeOf i₀) - δf (edgeOf i₀) = 0
        rw [hδf_eq, if_pos ⟨i₀, rfl⟩]
        dsimp only [δ]; linarith
      have hcard_lt : flow'.support.card < G.flow.support.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsupp_sub,
          fun heq => hi₀_dropped (heq ▸ hedge_mem i₀)⟩)
      let G₁ : GSNetwork d := {
        flow := flow'
        flow_pos := fun e he => lt_of_le_of_ne (hflow'_nn e) (Ne.symm (Finsupp.mem_support_iff.mp he))
        non_loop := fun e he => G.non_loop e (hsupp_sub he)
      }
      -- `G₁` is admissible for `μ`
      have hG₁_adm : G₁.Admissible μ := by
        rw [GSNetwork.Admissible, ← hAdm]
        unfold GSNetwork.netFlow
        change flow'.sum _ = G.flow.sum _
        rw [Finsupp.sum_of_support_subset _ hsupp_sub _ (by intro; simp), Finsupp.sum]
        have hsplit : ∀ e ∈ G.flow.support,
            Finsupp.single e.1 (flow' e) - Finsupp.single e.2 (flow' e) =
            (Finsupp.single e.1 (G.flow e) - Finsupp.single e.2 (G.flow e)) -
            (∑ i : Fin k, if edgeOf i = e then
              Finsupp.single (L.get i) δ - Finsupp.single (L.get (nxt i)) δ else 0) := by
          intro e _
          change Finsupp.single e.1 (G.flow e - δf e) - Finsupp.single e.2 (G.flow e - δf e) = _
          by_cases hex : ∃ i : Fin k, edgeOf i = e
          · obtain ⟨i, rfl⟩ := hex
            have hδe : δf (edgeOf i) = δ := by rw [hδf_eq, if_pos ⟨i, rfl⟩]
            have hsum_i : (∑ j : Fin k, if edgeOf j = edgeOf i then
                Finsupp.single (L.get j) δ - Finsupp.single (L.get (nxt j)) δ else 0) =
                Finsupp.single (L.get i) δ - Finsupp.single (L.get (nxt i)) δ := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; rw [if_neg (fun h => hji (hedge_inj h))]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hδe, hsum_i]
            ext x
            simp only [Finsupp.sub_apply, Finsupp.single_apply, edgeOf]
            split_ifs <;> ring
          · have hδe : δf e = 0 := by rw [hδf_eq, if_neg hex]
            have hsum_0 : (∑ j : Fin k, if edgeOf j = e then
                Finsupp.single (L.get j) δ - Finsupp.single (L.get (nxt j)) δ else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h => hex ⟨j, h⟩)]
            rw [hδe, hsum_0, sub_zero, sub_zero]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        have hzero : ∑ e ∈ G.flow.support, ∑ i : Fin k,
            (if edgeOf i = e then Finsupp.single (L.get i) δ - Finsupp.single (L.get (nxt i)) δ else 0) = 0 := by
          rw [Finset.sum_comm]
          have hinner : ∀ i : Fin k, ∑ e ∈ G.flow.support,
              (if edgeOf i = e then Finsupp.single (L.get i) δ - Finsupp.single (L.get (nxt i)) δ else 0) =
              Finsupp.single (L.get i) δ - Finsupp.single (L.get (nxt i)) δ := fun i => by
            rw [Finset.sum_ite_eq, if_pos (hedge_mem i)]
          rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_sub_distrib]
          have hbij : ∑ i : Fin k, Finsupp.single (L.get (nxt i)) δ =
              ∑ i : Fin k, Finsupp.single (L.get i) δ := by
            refine Fintype.sum_bijective nxt ?_ _ _ (fun _ => rfl)
            refine (Fintype.bijective_iff_injective_and_card nxt).mpr ⟨fun a b hab => ?_, rfl⟩
            have hv := congrArg Fin.val hab; dsimp only [nxt] at hv
            have ha := a.2; have hb := b.2
            by_cases h1 : a.1 + 1 < k <;> by_cases h2 : b.1 + 1 < k
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
            · have : b.1 + 1 = k := by omega
              rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
            · have : a.1 + 1 = k := by omega
              rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
            · exact Fin.ext (by omega)
          rw [hbij, sub_self]
        rw [hzero, sub_zero]
      -- `G₁.cost p < G.cost p`
      have hcost_lt : G₁.cost p < G.cost p := by
        rw [cost_eq_sum, cost_eq_sum]
        change ∑ e ∈ flow'.support, dist e.1 e.2 * (flow' e) ^ p < _
        have hsum_eq : ∑ e ∈ flow'.support, dist e.1 e.2 * (flow' e) ^ p =
            ∑ e ∈ G.flow.support, dist e.1 e.2 * (flow' e) ^ p :=
          Finset.sum_subset hsupp_sub fun e _ hnot => by
            rw [Finsupp.notMem_support_iff.mp hnot, Real.zero_rpow hp0.ne', mul_zero]
        rw [hsum_eq]
        refine Finset.sum_lt_sum (fun e he => ?_) ⟨edgeOf i₀, hedge_mem i₀, ?_⟩
        · refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
          refine Real.rpow_le_rpow (hflow'_nn e) ?_ hp0.le
          change G.flow e - δf e ≤ G.flow e
          rw [hδf_eq]; split_ifs <;> linarith
        · refine mul_lt_mul_of_pos_left ?_ (dist_pos.mpr (G.non_loop _ (hedge_mem i₀)))
          rw [Finsupp.notMem_support_iff.mp hi₀_dropped, Real.zero_rpow hp0.ne']
          exact Real.rpow_pos_of_pos (G.flow_pos _ (hedge_mem i₀)) p
      obtain ⟨G', hG'adm, hG'dag, hG'le, _⟩ := ih G₁ (show flow'.support.card ≤ m by omega) hG₁_adm
      exact ⟨G', hG'adm, hG'dag, hG'le.trans hcost_lt.le, fun _ => lt_of_le_of_lt hG'le hcost_lt⟩

/-- In a finite DAG with nonempty edge support, there exists a simple directed path from a vertex
with `inEdges = ∅` to a vertex with `outEdges = ∅` (passing through at least one edge). -/
private lemma dag_exists_source_to_sink_path {d : ℕ} {G : GSNetwork d} (hdag : IsDAG G)
    (hne : G.flow.support.Nonempty) :
    ∃ (P : List (Rn d)) (h2 : 2 ≤ P.length), P.Nodup ∧
      (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) ∧
      G.inEdges (P[0]'(by omega)) = ∅ ∧
      G.outEdges (P[P.length - 1]'(by omega)) = ∅ := by
  classical
  -- Extend a simple directed path both backward (until `inEdges = ∅`) and forward (until `outEdges = ∅`)
  have hback : ∀ (n : ℕ) (P : List (Rn d)), P.Nodup → 2 ≤ P.length →
      (∀ x ∈ P, x ∈ G.vertices) →
      (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) →
      G.vertices.card - P.length ≤ n →
      ∃ (Q : List (Rn d)) (h2 : 2 ≤ Q.length), Q.Nodup ∧
        (∀ x ∈ Q, x ∈ G.vertices) ∧
        (∀ i (hi : i + 1 < Q.length), (Q[i], Q[i + 1]) ∈ G.flow.support) ∧
        G.inEdges (Q[0]'(by omega)) = ∅ := by
    intro n; induction n with
    | zero =>
      intro P hnd h2 hsub hstep hcard
      by_cases hin : (G.inEdges (P[0]'(by omega))).Nonempty
      · obtain ⟨e, he⟩ := hin
        have he' := mem_inEdges_iff.mp he
        have hP_card : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnd
        have hP_sub : P.toFinset ⊆ G.vertices := fun z hz => hsub z (List.mem_toFinset.mp hz)
        have heq_set : P.toFinset = G.vertices := Finset.eq_of_subset_of_card_le hP_sub (by omega)
        have hy_mem : e.1 ∈ P := List.mem_toFinset.mp (heq_set.symm ▸ fst_mem_vertices he'.1)
        obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
        have hk0 : k ≠ 0 := fun h0 => by
          subst h0; exact G.non_loop e he'.1 (hPk.symm.trans he'.2.symm)
        let C := P.take (k + 1)
        have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
        exfalso; refine hdag C (by omega) hnd.take fun i => ?_
        have hi : i.1 < k + 1 := hClen ▸ i.2
        by_cases hlast : i.1 = k
        · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
          have h1 : C.get i = e.1 := by simp only [C, List.get_eq_getElem, List.getElem_take]; simpa [hlast] using hPk
          have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[0]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
          rw [h1, h2', ← he'.2]; exact he'.1
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C.get i = P[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
          have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[i.1 + 1]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
          rw [h1, h2']; exact hstep i.1 (by omega)
      · exact ⟨P, h2, hnd, hsub, hstep, Finset.not_nonempty_iff_eq_empty.mp hin⟩
    | succ m ih =>
      intro P hnd h2 hsub hstep hcard
      by_cases hin : (G.inEdges (P[0]'(by omega))).Nonempty
      · obtain ⟨e, he⟩ := hin
        have he' := mem_inEdges_iff.mp he
        by_cases hy_mem : e.1 ∈ P
        · obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
          have hk0 : k ≠ 0 := fun h0 => by
            subst h0; exact G.non_loop e he'.1 (hPk.symm.trans he'.2.symm)
          let C := P.take (k + 1)
          have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
          exfalso; refine hdag C (by omega) hnd.take fun i => ?_
          have hi : i.1 < k + 1 := hClen ▸ i.2
          by_cases hlast : i.1 = k
          · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
            have h1 : C.get i = e.1 := by simp only [C, List.get_eq_getElem, List.getElem_take]; simpa [hlast] using hPk
            have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[0]'(by omega) := by
              simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
            rw [h1, h2', ← he'.2]; exact he'.1
          · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : C.get i = P[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
            have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[i.1 + 1]'(by omega) := by
              simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
            rw [h1, h2']; exact hstep i.1 (by omega)
        · refine ih (e.1 :: P) (List.nodup_cons.mpr ⟨hy_mem, hnd⟩) (by simp; omega) ?_ ?_ (by simp; omega)
          · intro z hz; rcases List.mem_cons.mp hz with rfl | hzP
            · exact fst_mem_vertices he'.1
            · exact hsub z hzP
          · intro i hi; cases i with
            | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [← he'.2]; exact he'.1
            | succ j => simp only [List.getElem_cons_succ]; exact hstep j (by simpa using hi)
      · exact ⟨P, h2, hnd, hsub, hstep, Finset.not_nonempty_iff_eq_empty.mp hin⟩
  -- Forward extension preserving `Q[0]`
  have hfwd : ∀ (n : ℕ) (P : List (Rn d)) (h2 : 2 ≤ P.length), P.Nodup →
      (∀ x ∈ P, x ∈ G.vertices) →
      (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) →
      G.inEdges (P[0]'(by omega)) = ∅ →
      G.vertices.card - P.length ≤ n →
      ∃ (Q : List (Rn d)) (h2Q : 2 ≤ Q.length), Q.Nodup ∧
        (∀ i (hi : i + 1 < Q.length), (Q[i], Q[i + 1]) ∈ G.flow.support) ∧
        G.inEdges (Q[0]'(by omega)) = ∅ ∧
        G.outEdges (Q[Q.length - 1]'(by omega)) = ∅ := by
    intro n; induction n with
    | zero =>
      intro P h2 hnd hsub hstep hsrc hcard
      by_cases hout : (G.outEdges (P[P.length - 1]'(by omega))).Nonempty
      · obtain ⟨e, he⟩ := hout
        have he' := mem_outEdges_iff.mp he
        have hP_card : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnd
        have hP_sub : P.toFinset ⊆ G.vertices := fun z hz => hsub z (List.mem_toFinset.mp hz)
        have heq_set : P.toFinset = G.vertices := Finset.eq_of_subset_of_card_le hP_sub (by omega)
        have hy_mem : e.2 ∈ P := List.mem_toFinset.mp (heq_set.symm ▸ snd_mem_vertices he'.1)
        obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
        have hkl : k < P.length - 1 := by
          by_contra hge; have hkeq : k = P.length - 1 := by omega
          have h1 : P[P.length - 1]'(by omega) = e.2 := by rw [← hPk]; congr 1; exact hkeq.symm
          exact G.non_loop e he'.1 (he'.2.trans h1)
        let C := P.drop k
        have hClen : C.length = P.length - k := List.length_drop
        exfalso; refine hdag C (by omega) hnd.drop fun i => ?_
        have hi : i.1 < P.length - k := hClen ▸ i.2
        by_cases hlast : i.1 + 1 = P.length - k
        · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
          have h1 : C.get i = e.1 := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]
            have : k + i.1 = P.length - 1 := by omega
            simpa [this] using he'.2.symm
          have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = e.2 := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]
            have h0 : (i.1 + 1) % (P.length - k) = 0 := by rw [← hClen, hmod]
            simpa [h0] using hPk
          rw [h1, h2']; exact he'.1
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C.get i = P[k + i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_drop]
          have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[k + i.1 + 1]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]; congr 1
            change k + (i.1 + 1) % C.length = k + i.1 + 1; rw [hmod]; omega
          rw [h1, h2']; exact hstep (k + i.1) (by omega)
      · exact ⟨P, h2, hnd, hstep, hsrc, Finset.not_nonempty_iff_eq_empty.mp hout⟩
    | succ m ih =>
      intro P h2 hnd hsub hstep hsrc hcard
      by_cases hout : (G.outEdges (P[P.length - 1]'(by omega))).Nonempty
      · obtain ⟨e, he⟩ := hout
        have he' := mem_outEdges_iff.mp he
        by_cases hy_mem : e.2 ∈ P
        · obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
          have hkl : k < P.length - 1 := by
            by_contra hge; have hkeq : k = P.length - 1 := by omega
            have h1 : P[P.length - 1]'(by omega) = e.2 := by rw [← hPk]; congr 1; exact hkeq.symm
            exact G.non_loop e he'.1 (he'.2.trans h1)
          let C := P.drop k
          have hClen : C.length = P.length - k := List.length_drop
          exfalso; refine hdag C (by omega) hnd.drop fun i => ?_
          have hi : i.1 < P.length - k := hClen ▸ i.2
          by_cases hlast : i.1 + 1 = P.length - k
          · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
            have h1 : C.get i = e.1 := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]
              have : k + i.1 = P.length - 1 := by omega
              simpa [this] using he'.2.symm
            have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = e.2 := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]
              have h0 : (i.1 + 1) % (P.length - k) = 0 := by rw [← hClen, hmod]
              simpa [h0] using hPk
            rw [h1, h2']; exact he'.1
          · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : C.get i = P[k + i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_drop]
            have h2' : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[k + i.1 + 1]'(by omega) := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]; congr 1
              change k + (i.1 + 1) % C.length = k + i.1 + 1; rw [hmod]; omega
            rw [h1, h2']; exact hstep (k + i.1) (by omega)
        · let P' := P ++ [e.2]
          have hnd' : P'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy =>
            by rw [List.mem_singleton.mp hy] at hxy; exact hy_mem (hxy ▸ hx)⟩
          have hsub' : ∀ z ∈ P', z ∈ G.vertices := fun z hz => by
            rcases List.mem_append.mp hz with hzP | hze
            · exact hsub z hzP
            · rw [List.mem_singleton.mp hze]; exact snd_mem_vertices he'.1
          have hstep' : ∀ i (hi : i + 1 < P'.length), (P'[i], P'[i + 1]) ∈ G.flow.support := by
            intro i hi
            have hlen' : P'.length = P.length + 1 := by simp [P']
            by_cases hlt : i + 1 < P.length
            · rw [show P'[i] = P[i]'(by omega) from List.getElem_append_left (by omega),
                show P'[i + 1] = P[i + 1]'hlt from List.getElem_append_left hlt]
              exact hstep i hlt
            · have hi_eq : i = P.length - 1 := by omega
              rw [show P'[i] = P[P.length - 1]'(by omega) by
                  rw [List.getElem_append_left (by omega)]; congr 1,
                show P'[i + 1] = e.2 by
                  rw [List.getElem_append_right (by omega)]; simp [show i + 1 - P.length = 0 by omega]]
              rw [← he'.2]; exact he'.1
          have hsrc' : G.inEdges (P'[0]'(by simp [P'])) = ∅ := by
            rw [show P'[0]'(by simp [P']) = P[0]'(by omega) from List.getElem_append_left (by omega)]
            exact hsrc
          exact ih P' (by simp [P']; omega) hnd' hsub' hstep' hsrc' (by simp [P']; omega)
      · exact ⟨P, h2, hnd, hstep, hsrc, Finset.not_nonempty_iff_eq_empty.mp hout⟩
  obtain ⟨e₀, he₀⟩ := hne
  have hP0_nd : ([e₀.1, e₀.2] : List (Rn d)).Nodup := by
    simp [G.non_loop e₀ he₀]
  obtain ⟨P₁, h2₁, hnd₁, hsub₁, hstep₁, hsrc₁⟩ := hback G.vertices.card [e₀.1, e₀.2] hP0_nd (by simp)
    (fun x hx => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fst_mem_vertices he₀
      · exact snd_mem_vertices he₀)
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using he₀)
    (by omega)
  exact hfwd G.vertices.card P₁ h2₁ hnd₁ hsub₁ hstep₁ hsrc₁ (by omega)

/-- **Multicommodity Flow Decomposition on Single-Source DAGs:**
Any DAG `G` admissible for `Finsupp.single S₀ (∑ i, dem i) - ∑ i, Finsupp.single (P i) (dem i)`
(with `dem i ≥ 0`, `P` injective, `∀ i, S₀ ≠ P i`) decomposes into `k` commodity flows
`f : Fin k → (Rn d × Rn d) → ℝ` with `0 ≤ f i e`, `∑_i f i e = G.flow e`, and exact commodity
Kirchhoff balance `Finsupp.single S₀ (dem i) - Finsupp.single (P i) (dem i)`. -/
lemma dag_commodity_decomp {d k : ℕ} (S₀ : Rn d) (P : Fin k → Rn d)
    (hP_inj : Function.Injective P) (hSP : ∀ i, S₀ ≠ P i) :
    ∀ (n : ℕ) (G : GSNetwork d) (dem : Fin k → ℝ),
      G.flow.support.card ≤ n → IsDAG G → (∀ i, 0 ≤ dem i) →
      G.Admissible (Finsupp.single S₀ (∑ i : Fin k, dem i) - ∑ i : Fin k, Finsupp.single (P i) (dem i)) →
      ∃ f : Fin k → (Rn d × Rn d) → ℝ,
        (∀ i e, 0 ≤ f i e) ∧
        (∀ i e, f i e ≤ dem i) ∧
        (∀ i e, e ∉ G.flow.support → f i e = 0) ∧
        (∀ e ∈ G.flow.support, ∑ i : Fin k, f i e = G.flow e) ∧
        (∀ i v, (∑ e ∈ G.outEdges v, f i e) - (∑ e ∈ G.inEdges v, f i e) =
          (Finsupp.single S₀ (dem i) - Finsupp.single (P i) (dem i)) v) := by
  classical
  intro n; induction n with
  | zero =>
    intro G dem hcard _ hdem hAdm
    have hemp : G.flow.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hnet0 : G.netFlow = 0 := by unfold GSNetwork.netFlow; rw [Finsupp.sum, hemp, Finset.sum_empty]
    have hμ0 : Finsupp.single S₀ (∑ i : Fin k, dem i) - ∑ i : Fin k, Finsupp.single (P i) (dem i) = 0 := by
      rw [← hAdm, hnet0]
    have hdem0 : ∀ i, dem i = 0 := by
      intro i
      have heval := congrArg (fun g : Rn d →₀ ℝ => g (P i)) hμ0
      simp only [Finsupp.sub_apply, Finsupp.zero_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, if_neg (hSP i), zero_sub] at heval
      have hsum : ∑ j : Fin k, (if P j = P i then dem j else 0) = dem i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [if_neg (fun h => hji (hP_inj h))]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at heval; linarith
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i _ => hdem i, fun _ _ _ => rfl,
      fun e he => by rw [hemp] at he; simp at he, ?_⟩
    intro i v; simp [hdem0 i]
  | succ m ih =>
    intro G dem hcard hdag hdem hAdm
    by_cases hemp : G.flow.support = ∅
    · exact ih G dem (by rw [hemp, Finset.card_empty]; omega) hdag hdem hAdm
    · obtain ⟨Q, hQ2, hQnd, hQstep, hQsrc, hQsink⟩ :=
        dag_exists_source_to_sink_path hdag (Finset.nonempty_iff_ne_empty.mpr hemp)
      set s := Q[0]'(by omega)
      set t := Q[Q.length - 1]'(by omega)
      -- Show `s = S₀` and `t = P i₀` for a unique `i₀`
      have hs_pos : 0 < G.netFlow s := by
        rw [netFlow_apply, hQsrc, Finset.sum_empty, sub_zero]
        exact Finset.sum_pos (fun e he => G.flow_pos e (mem_outEdges_iff.mp he).1)
          ⟨(Q[0]'(by omega), Q[1]'(by omega)), mem_outEdges_iff.mpr ⟨hQstep 0 (by omega), rfl⟩⟩
      have hs_eq : s = S₀ := by
        rw [hAdm] at hs_pos
        by_contra hne
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hne),
          Finsupp.finsetSum_apply, zero_sub] at hs_pos
        have hnn : 0 ≤ ∑ i : Fin k, if P i = s then dem i else 0 :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hdem i; exact le_rfl]
        linarith
      have ht_neg : G.netFlow t < 0 := by
        rw [netFlow_apply, hQsink, Finset.sum_empty, zero_sub, neg_lt_zero]
        have hlast_e : (Q[Q.length - 2]'(by omega), t) ∈ G.flow.support := by
          have := hQstep (Q.length - 2) (by omega)
          simpa only [show Q.length - 2 + 1 = Q.length - 1 by omega] using this
        exact Finset.sum_pos (fun e he => G.flow_pos e (mem_inEdges_iff.mp he).1)
          ⟨(Q[Q.length - 2]'(by omega), t), mem_inEdges_iff.mpr ⟨hlast_e, rfl⟩⟩
      have hex_i₀ : ∃ i₀ : Fin k, t = P i₀ := by
        rw [hAdm] at ht_neg
        by_contra hall; push Not at hall
        simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at ht_neg
        have h0 : ∑ i : Fin k, (if P i = t then dem i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (Ne.symm (hall i))
        rw [h0, sub_zero] at ht_neg
        have hnn : 0 ≤ if S₀ = t then ∑ i : Fin k, dem i else 0 := by
          split_ifs
          · exact Finset.sum_nonneg fun i _ => hdem i
          · exact le_rfl
        linarith
      obtain ⟨i₀, ht_eq⟩ := hex_i₀
      -- Collect the `Q.length - 1` distinct edges along `Q`
      set lenE := Q.length - 1
      have hlenE : 1 ≤ lenE := by omega
      let edgeOf : Fin lenE → Rn d × Rn d := fun r => (Q[r.1]'(by omega), Q[r.1 + 1]'(by omega))
      have hedge_mem : ∀ r : Fin lenE, edgeOf r ∈ G.flow.support := fun r => hQstep r.1 (by omega)
      have hedge_inj : Function.Injective edgeOf := fun r₁ r₂ h => by
        have h1 : Q[r₁.1]'(by omega) = Q[r₂.1]'(by omega) := congrArg Prod.fst h
        exact Fin.ext ((List.Nodup.getElem_inj_iff hQnd).mp h1)
      have hne_u : (Finset.univ : Finset (Fin lenE)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set δ : ℝ := Finset.univ.inf' hne_u (fun r => G.flow (edgeOf r))
      have hδ_pos : 0 < δ := by
        dsimp only [δ]; rw [Finset.lt_inf'_iff hne_u]
        exact fun r _ => G.flow_pos (edgeOf r) (hedge_mem r)
      have hδ_le : ∀ r : Fin lenE, δ ≤ G.flow (edgeOf r) := fun r =>
        Finset.inf'_le (fun j => G.flow (edgeOf j)) (Finset.mem_univ r)
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne_u (fun r => G.flow (edgeOf r))
      -- `δ ≤ dem i₀` because `dem i₀ = -G.netFlow (P i₀) = inFlow (P i₀) ≥ G.flow (last edge) ≥ δ`
      have hδ_le_dem : δ ≤ dem i₀ := by
        have hnet_t : G.netFlow t = -dem i₀ := by
          rw [hAdm, ht_eq]
          simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (hSP i₀),
            Finsupp.finsetSum_apply, zero_sub]
          congr 1
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hji; rw [if_neg (fun h => hji (hP_inj h))]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hlast_le : G.flow (edgeOf ⟨lenE - 1, by omega⟩) ≤ ∑ e ∈ G.inEdges t, G.flow e := by
          refine Finset.single_le_sum (fun e he => (G.flow_pos e (mem_inEdges_iff.mp he).1).le) ?_
          refine mem_inEdges_iff.mpr ⟨hedge_mem ⟨lenE - 1, by omega⟩, ?_⟩
          simp only [edgeOf, t]; congr 1; omega
        rw [netFlow_apply, hQsink, Finset.sum_empty, zero_sub] at hnet_t
        linarith [hδ_le ⟨lenE - 1, by omega⟩]
      -- Subtract `δ` along `Q`
      let δf : (Rn d × Rn d) →₀ ℝ := ∑ r : Fin lenE, Finsupp.single (edgeOf r) δ
      let flow' : (Rn d × Rn d) →₀ ℝ := G.flow - δf
      have hδf_eq : ∀ e, δf e = if ∃ r : Fin lenE, edgeOf r = e then δ else 0 := by
        intro e; rw [Finsupp.finsetSum_apply]
        split_ifs with hex
        · obtain ⟨r, hr⟩ := hex
          rw [Finset.sum_eq_single r]
          · simp [hr]
          · intro j _ hjr; exact Finsupp.single_eq_of_ne (fun h => hjr (hedge_inj (h.symm.trans hr.symm)))
          · intro h; exact absurd (Finset.mem_univ r) h
        · refine Finset.sum_eq_zero fun j _ => ?_
          exact Finsupp.single_eq_of_ne (fun h => hex ⟨j, h.symm⟩)
      have hflow'_nn : ∀ e, 0 ≤ flow' e := fun e => by
        change 0 ≤ G.flow e - δf e; rw [hδf_eq]
        split_ifs with hex
        · obtain ⟨r, rfl⟩ := hex; linarith [hδ_le r]
        · by_cases he : e ∈ G.flow.support
          · linarith [G.flow_pos e he]
          · rw [Finsupp.notMem_support_iff.mp he]; linarith
      have hsupp_sub : flow'.support ⊆ G.flow.support := by
        intro e he; rw [Finsupp.mem_support_iff] at he ⊢
        intro h0; apply he; change G.flow e - δf e = 0
        have hnot : ¬ ∃ r : Fin lenE, edgeOf r = e := fun ⟨r, hr⟩ =>
          (Finsupp.mem_support_iff.mp (hr ▸ hedge_mem r)) h0
        rw [h0, hδf_eq, if_neg hnot, sub_zero]
      have hr₀_dropped : edgeOf r₀ ∉ flow'.support := by
        rw [Finsupp.notMem_support_iff]
        change G.flow (edgeOf r₀) - δf (edgeOf r₀) = 0
        rw [hδf_eq, if_pos ⟨r₀, rfl⟩]; dsimp only [δ]; linarith
      have hcard_lt : flow'.support.card < G.flow.support.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsupp_sub,
          fun heq => hr₀_dropped (heq ▸ hedge_mem r₀)⟩)
      let G' : GSNetwork d := {
        flow := flow'
        flow_pos := fun e he => lt_of_le_of_ne (hflow'_nn e) (Ne.symm (Finsupp.mem_support_iff.mp he))
        non_loop := fun e he => G.non_loop e (hsupp_sub he)
      }
      have hG'_dag : IsDAG G' := fun L hL hLnd hLdir =>
        hdag L hL hLnd fun i => hsupp_sub (hLdir i)
      -- Telescoping divergence of `δf`: `Finsupp.single S₀ δ - Finsupp.single (P i₀) δ`
      have hδf_div : ∀ v : Rn d,
          (∑ e ∈ G.outEdges v, δf e) - (∑ e ∈ G.inEdges v, δf e) =
          (Finsupp.single S₀ δ - Finsupp.single (P i₀) δ) v := by
        intro v
        have hsum_tel : ∑ r : Fin lenE,
            (Finsupp.single (edgeOf r).1 δ - Finsupp.single (edgeOf r).2 δ) v =
            (Finsupp.single S₀ δ - Finsupp.single (P i₀) δ) v := by
          have hfn : ∀ r : Fin lenE,
              (Finsupp.single (edgeOf r).1 δ - Finsupp.single (edgeOf r).2 δ) v =
              (Finsupp.single (Q[r.1]'(by omega)) δ) v - (Finsupp.single (Q[r.1 + 1]'(by omega)) δ) v :=
            fun r => rfl
          simp_rw [hfn]
          have htel : ∀ a (ha : a ≤ lenE),
              ∑ r : Fin a, ((Finsupp.single (Q[r.1]'(by omega)) δ) v -
                (Finsupp.single (Q[r.1 + 1]'(by omega)) δ) v) =
              (Finsupp.single (Q[0]'(by omega)) δ) v - (Finsupp.single (Q[a]'(by omega)) δ) v := by
            intro a; induction a with
            | zero => intro _; simp
            | succ b ihb =>
              intro hb
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ihb (by omega)]
              ring
          have ht := htel lenE le_rfl
          rw [ht, show Q[0]'(by omega) = s by rfl, hs_eq, show Q[lenE]'(by omega) = t by rfl, ht_eq]
          simp [Finsupp.sub_apply]
        have hout_eq : ∑ e ∈ G.outEdges v, δf e =
            ∑ r : Fin lenE, (Finsupp.single (edgeOf r).1 δ) v := by
          rw [Finset.sum_congr rfl (fun e _ => hδf_eq e)]
          have hsub : Finset.univ.image edgeOf ⊆ G.flow.support := by
            intro e he; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he; exact hedge_mem r
          have h1 : ∑ e ∈ G.outEdges v, (if ∃ r : Fin lenE, edgeOf r = e then δ else 0) =
              ∑ e ∈ (Finset.univ.image edgeOf).filter (fun e => e.1 = v), δ := by
            rw [← Finset.sum_filter]
            have hfeq : (G.outEdges v).filter (fun e => ∃ r : Fin lenE, edgeOf r = e) =
                (Finset.univ.image edgeOf).filter (fun e => e.1 = v) := by
              ext e; simp only [Finset.mem_filter, mem_outEdges_iff, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨⟨r, hr⟩, h1⟩ => ⟨⟨hr ▸ hedge_mem r, h1⟩, ⟨r, hr⟩⟩⟩
            rw [hfeq]
          rw [h1, Finset.sum_filter, Finset.sum_image (fun r₁ _ r₂ _ h => hedge_inj h)]
          refine Finset.sum_congr rfl fun r _ => by simp [Finsupp.single_apply]
        have hin_eq : ∑ e ∈ G.inEdges v, δf e =
            ∑ r : Fin lenE, (Finsupp.single (edgeOf r).2 δ) v := by
          rw [Finset.sum_congr rfl (fun e _ => hδf_eq e)]
          have h1 : ∑ e ∈ G.inEdges v, (if ∃ r : Fin lenE, edgeOf r = e then δ else 0) =
              ∑ e ∈ (Finset.univ.image edgeOf).filter (fun e => e.2 = v), δ := by
            rw [← Finset.sum_filter]
            have hfeq : (G.inEdges v).filter (fun e => ∃ r : Fin lenE, edgeOf r = e) =
                (Finset.univ.image edgeOf).filter (fun e => e.2 = v) := by
              ext e; simp only [Finset.mem_filter, mem_inEdges_iff, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨⟨r, hr⟩, h1⟩ => ⟨⟨hr ▸ hedge_mem r, h1⟩, ⟨r, hr⟩⟩⟩
            rw [hfeq]
          rw [h1, Finset.sum_filter, Finset.sum_image (fun r₁ _ r₂ _ h => hedge_inj h)]
          refine Finset.sum_congr rfl fun r _ => by simp [Finsupp.single_apply]
        rw [hout_eq, hin_eq, ← Finset.sum_sub_distrib]
        exact hsum_tel
      -- Updated demands `dem' = update dem i₀ (dem i₀ - δ)`
      let dem' : Fin k → ℝ := Function.update dem i₀ (dem i₀ - δ)
      have hdem'_nn : ∀ i, 0 ≤ dem' i := fun i => by
        dsimp only [dem']
        by_cases hi : i = i₀
        · subst hi; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hi]; exact hdem i
      have hG'_adm : G'.Admissible (Finsupp.single S₀ (∑ i : Fin k, dem' i) -
          ∑ i : Fin k, Finsupp.single (P i) (dem' i)) := by
        ext v
        have hG'_net : G'.netFlow v = G.netFlow v - ((∑ e ∈ G.outEdges v, δf e) - (∑ e ∈ G.inEdges v, δf e)) := by
          rw [netFlow_apply, netFlow_apply]
          have hout' : ∑ e ∈ G'.outEdges v, G'.flow e = ∑ e ∈ G.outEdges v, (G.flow e - δf e) := by
            have hsub' : G'.outEdges v ⊆ G.outEdges v := fun e he => by
              rw [mem_outEdges_iff] at he ⊢; exact ⟨hsupp_sub he.1, he.2⟩
            exact Finset.sum_subset hsub' fun e he hnot => by
              have : e ∉ flow'.support := fun h => hnot (mem_outEdges_iff.mpr ⟨h, (mem_outEdges_iff.mp he).2⟩)
              exact Finsupp.notMem_support_iff.mp this
          have hin' : ∑ e ∈ G'.inEdges v, G'.flow e = ∑ e ∈ G.inEdges v, (G.flow e - δf e) := by
            have hsub' : G'.inEdges v ⊆ G.inEdges v := fun e he => by
              rw [mem_inEdges_iff] at he ⊢; exact ⟨hsupp_sub he.1, he.2⟩
            exact Finset.sum_subset hsub' fun e he hnot => by
              have : e ∉ flow'.support := fun h => hnot (mem_inEdges_iff.mpr ⟨h, (mem_inEdges_iff.mp he).2⟩)
              exact Finsupp.notMem_support_iff.mp this
          rw [hout', hin', Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
        rw [hG'_net, hAdm, hδf_div v]
        have hsum_dem' : ∑ i : Fin k, dem' i = (∑ i : Fin k, dem i) - δ := by
          dsimp only [dem']
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ dem (Finset.mem_univ i₀), Function.update_self]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, Function.update dem i₀ (dem i₀ - δ) i =
              ∑ i ∈ Finset.univ.erase i₀, dem i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [hrest]; ring
        have hsum_single' : (∑ i : Fin k, Finsupp.single (P i) (dem' i)) v =
            (∑ i : Fin k, Finsupp.single (P i) (dem i)) v - (Finsupp.single (P i₀) δ) v := by
          dsimp only [dem']
          simp only [Finsupp.finsetSum_apply]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, Finsupp.single (P i) (Function.update dem i₀ (dem i₀ - δ) i) v =
              ∑ i ∈ Finset.univ.erase i₀, Finsupp.single (P i) (dem i) v :=
            Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest, Finsupp.single_sub, Finsupp.sub_apply]; ring
        simp only [Finsupp.sub_apply, hsum_dem', hsum_single', Finsupp.single_sub]; ring
      obtain ⟨f', hf'_nn, hf'_le, hf'_supp, hf'_sum, hf'_div⟩ :=
        ih G' dem' (show flow'.support.card ≤ m by omega) hG'_dag hdem'_nn hG'_adm
      -- Add `δf` onto commodity `i₀`
      let f : Fin k → (Rn d × Rn d) → ℝ := fun i e =>
        f' i e + if i = i₀ then δf e else 0
      refine ⟨f, fun i e => ?_, fun i e => ?_, fun i e he => ?_, fun e he => ?_, fun i v => ?_⟩
      · dsimp only [f]
        have hδnn : 0 ≤ δf e := by rw [hδf_eq]; split_ifs <;> linarith
        split_ifs <;> linarith [hf'_nn i e]
      · dsimp only [f]
        have hδle : δf e ≤ δ := by rw [hδf_eq]; split_ifs <;> linarith
        by_cases hi : i = i₀
        · rw [hi, if_pos rfl]
          have h1 := hf'_le i₀ e
          have hdem_i₀ : dem' i₀ = dem i₀ - δ := Function.update_self i₀ _ dem
          rw [hdem_i₀] at h1
          linarith
        · have h1 := hf'_le i e
          have hdem_i : dem' i = dem i := Function.update_of_ne hi _ dem
          rw [hdem_i] at h1
          simp only [if_neg hi, add_zero]; exact h1
      · dsimp only [f]
        have h1 : f' i e = 0 := hf'_supp i e (fun h => he (hsupp_sub h))
        have h2 : δf e = 0 := by
          rw [hδf_eq, if_neg (fun ⟨r, hr⟩ => he (hr ▸ hedge_mem r))]
        simp [h1, h2]
      · dsimp only [f]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i₀)]
        by_cases he' : e ∈ G'.flow.support
        · rw [hf'_sum e he']
          change (G.flow e - δf e) + δf e = G.flow e; ring
        · have h0 : ∑ i : Fin k, f' i e = 0 := Finset.sum_eq_zero fun i _ => hf'_supp i e he'
          have hfeq : G.flow e - δf e = 0 := Finsupp.notMem_support_iff.mp he'
          linarith
      · dsimp only [f]
        have hout_f' : ∑ e ∈ G.outEdges v, f' i e = ∑ e ∈ G'.outEdges v, f' i e := by
          symm
          have hsub' : G'.outEdges v ⊆ G.outEdges v := fun e he => by
            rw [mem_outEdges_iff] at he ⊢; exact ⟨hsupp_sub he.1, he.2⟩
          exact Finset.sum_subset hsub' fun e he hnot =>
            hf'_supp i e fun h => hnot (mem_outEdges_iff.mpr ⟨h, (mem_outEdges_iff.mp he).2⟩)
        have hin_f' : ∑ e ∈ G.inEdges v, f' i e = ∑ e ∈ G'.inEdges v, f' i e := by
          symm
          have hsub' : G'.inEdges v ⊆ G.inEdges v := fun e he => by
            rw [mem_inEdges_iff] at he ⊢; exact ⟨hsupp_sub he.1, he.2⟩
          exact Finset.sum_subset hsub' fun e he hnot =>
            hf'_supp i e fun h => hnot (mem_inEdges_iff.mpr ⟨h, (mem_inEdges_iff.mp he).2⟩)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hout_f', hin_f']
        by_cases hi : i = i₀
        · rw [hi]
          simp only [ite_true]
          have h1 := hf'_div i₀ v
          have h2 := hδf_div v
          have hdem_i₀ : dem' i₀ = dem i₀ - δ := Function.update_self i₀ _ dem
          rw [hdem_i₀] at h1
          simp only [Finsupp.sub_apply, Finsupp.single_sub] at h1 h2 ⊢
          linarith
        · simp only [if_neg hi, Finset.sum_const_zero, add_zero]
          have h1 := hf'_div i v
          have hdem_i : dem' i = dem i := Function.update_of_ne hi _ dem
          rwa [hdem_i] at h1

/-! ### 4. Graph-Cut Invariants & Lemma 3(2) Unique Global Optimality -/

/-- Forward graph-cut invariant on a single-source commodity DAG `H`:
if `⟪e.2, z⟫ ≤ ⟪e.1, z⟫` for every active edge `e` of commodity `f` and `⟪S₀, z⟫ ≤ c`,
then `⟪w, z⟫ ≤ c` for every vertex `w` incident to an active edge of `f`. -/
private lemma commodity_cut_upper {d : ℕ} {G : GSNetwork d} (hdag : IsDAG G)
    {S₀ P₀ : Rn d} {m₀ : ℝ} (hm₀ : 0 ≤ m₀) {f : (Rn d × Rn d) → ℝ}
    (hf_nn : ∀ e, 0 ≤ f e) (hf_supp : ∀ e, e ∉ G.flow.support → f e = 0)
    (hf_div : ∀ v, (∑ e ∈ G.outEdges v, f e) - (∑ e ∈ G.inEdges v, f e) =
      (Finsupp.single S₀ m₀ - Finsupp.single P₀ m₀) v)
    (z : Rn d) (c : ℝ) (hS₀ : ⟪S₀, z⟫_ℝ ≤ c)
    (hstep : ∀ e ∈ G.flow.support, 0 < f e → ⟪e.2, z⟫_ℝ ≤ ⟪e.1, z⟫_ℝ) :
    ∀ e ∈ G.flow.support, 0 < f e → ⟪e.1, z⟫_ℝ ≤ c ∧ ⟪e.2, z⟫_ℝ ≤ c := by
  classical
  -- Show no vertex `w` incident to a positive-`f` edge can have `c < ⟪w, z⟫`
  set H : Finset (Rn d × Rn d) := G.flow.support.filter fun e => 0 < f e
  set V_H : Finset (Rn d) := H.image Prod.fst ∪ H.image Prod.snd
  suffices hno : ∀ w ∈ V_H, ⟪w, z⟫_ℝ ≤ c by
    intro e he hfe
    have heH : e ∈ H := Finset.mem_filter.mpr ⟨he, hfe⟩
    exact ⟨hno e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heH)),
      hno e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heH))⟩
  intro w hw
  by_contra hgt
  push Not at hgt
  -- Walk backward inside `H` from `w`: every vertex keeps `c < ⟪·, z⟫`, and since `G` is a DAG,
  -- we reach a vertex `u ∈ V_H` with `c < ⟪u, z⟫` and NO incoming edge in `H`!
  have hwalk : ∀ (n : ℕ) (Q : List (Rn d)), Q.Nodup → (hne : Q ≠ []) →
      (∀ x ∈ Q, x ∈ V_H) →
      (∀ i (hi : i + 1 < Q.length), (Q[i], Q[i + 1]) ∈ H) →
      c < ⟪Q[0]'(List.length_pos_of_ne_nil hne), z⟫_ℝ →
      V_H.card - Q.length ≤ n →
      ∃ u ∈ V_H, c < ⟪u, z⟫_ℝ ∧ ∀ e ∈ H, e.2 ≠ u := by
    intro n; induction n with
    | zero =>
      intro Q hnd hne hsub hst hc0 hcard
      set u := Q[0]'(List.length_pos_of_ne_nil hne)
      by_cases hex : ∃ e ∈ H, e.2 = u
      · obtain ⟨e, heH, he2⟩ := hex
        have hQ_card : Q.toFinset.card = Q.length := List.toFinset_card_of_nodup hnd
        have hQ_sub : Q.toFinset ⊆ V_H := fun x hx => hsub x (List.mem_toFinset.mp hx)
        have heq_set : Q.toFinset = V_H := Finset.eq_of_subset_of_card_le hQ_sub (by omega)
        have he1_in : e.1 ∈ Q := List.mem_toFinset.mp (heq_set.symm ▸
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ heH))
        obtain ⟨k, hk, hQk⟩ := List.getElem_of_mem he1_in
        have hk0 : k ≠ 0 := fun h0 => by
          subst h0; exact G.non_loop e (Finset.mem_filter.mp heH).1 (hQk.symm.trans he2.symm)
        let C := Q.take (k + 1)
        have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
        exfalso; refine hdag C (by omega) hnd.take fun i => ?_
        have hi : i.1 < k + 1 := hClen ▸ i.2
        by_cases hlast : i.1 = k
        · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
          have h1 : C.get i = e.1 := by simp only [C, List.get_eq_getElem, List.getElem_take]; simpa [hlast] using hQk
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = u := by
            simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
          rw [h1, h2, ← he2]; exact (Finset.mem_filter.mp heH).1
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C.get i = Q[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = Q[i.1 + 1]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
          rw [h1, h2]; exact (Finset.mem_filter.mp (hst i.1 (by omega))).1
      · push Not at hex
        exact ⟨u, hsub u (List.getElem_mem _), hc0, hex⟩
    | succ m ih =>
      intro Q hnd hne hsub hst hc0 hcard
      set u := Q[0]'(List.length_pos_of_ne_nil hne)
      by_cases hex : ∃ e ∈ H, e.2 = u
      · obtain ⟨e, heH, he2⟩ := hex
        by_cases he1_in : e.1 ∈ Q
        · obtain ⟨k, hk, hQk⟩ := List.getElem_of_mem he1_in
          have hk0 : k ≠ 0 := fun h0 => by
            subst h0; exact G.non_loop e (Finset.mem_filter.mp heH).1 (hQk.symm.trans he2.symm)
          let C := Q.take (k + 1)
          have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
          exfalso; refine hdag C (by omega) hnd.take fun i => ?_
          have hi : i.1 < k + 1 := hClen ▸ i.2
          by_cases hlast : i.1 = k
          · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
            have h1 : C.get i = e.1 := by simp only [C, List.get_eq_getElem, List.getElem_take]; simpa [hlast] using hQk
            have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = u := by
              simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
            rw [h1, h2, ← he2]; exact (Finset.mem_filter.mp heH).1
          · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : C.get i = Q[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
            have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = Q[i.1 + 1]'(by omega) := by
              simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
            rw [h1, h2]; exact (Finset.mem_filter.mp (hst i.1 (by omega))).1
        · have he1_gt : c < ⟪e.1, z⟫_ℝ :=
            lt_of_lt_of_le hc0 (he2 ▸ hstep e (Finset.mem_filter.mp heH).1 (Finset.mem_filter.mp heH).2)
          refine ih (e.1 :: Q) (List.nodup_cons.mpr ⟨he1_in, hnd⟩) (List.cons_ne_nil _ _) ?_ ?_
            (by simpa using he1_gt) (by simp; omega)
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hxQ
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ heH)
            · exact hsub x hxQ
          · intro i hi; cases i with
            | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; change (e.1, u) ∈ H; rw [← he2]; exact heH
            | succ j => simp only [List.getElem_cons_succ]; exact hst j (by simpa using hi)
      · push Not at hex
        exact ⟨u, hsub u (List.getElem_mem _), hc0, hex⟩
  obtain ⟨u, huV, hu_gt, hu_noin⟩ := hwalk V_H.card [w] (List.nodup_singleton w) (by simp)
    (by simp [hw]) (fun i hi => by simp at hi) (by simpa using hgt) (by omega)
  -- `u ∈ V_H` has no incoming edge in `H`, so it must have an outgoing edge in `H`!
  have hout_pos : 0 < ∑ e ∈ G.outEdges u, f e := by
    rcases Finset.mem_union.mp huV with h1 | h2
    · obtain ⟨e, heH, he1⟩ := Finset.mem_image.mp h1
      have heG := (Finset.mem_filter.mp heH).1
      have hfe := (Finset.mem_filter.mp heH).2
      exact lt_of_lt_of_le hfe (Finset.single_le_sum (fun x _ => hf_nn x) (mem_outEdges_iff.mpr ⟨heG, he1⟩))
    · obtain ⟨e, heH, he2⟩ := Finset.mem_image.mp h2
      exact absurd he2 (hu_noin e heH)
  have hin_zero : ∑ e ∈ G.inEdges u, f e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have he' := mem_inEdges_iff.mp he
    by_contra hne0
    have hpos : 0 < f e := lt_of_le_of_ne (hf_nn e) (Ne.symm hne0)
    exact hu_noin e (Finset.mem_filter.mpr ⟨he'.1, hpos⟩) he'.2
  have hdiv := hf_div u
  rw [hin_zero, sub_zero] at hdiv
  have hu_ne_S₀ : S₀ ≠ u := fun heq => by subst heq; linarith
  simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hu_ne_S₀, zero_sub] at hdiv
  have hle0 : -(if P₀ = u then m₀ else 0) ≤ 0 := by
    split_ifs <;> linarith
  linarith

/-- Backward graph-cut invariant on a single-source commodity DAG `H`:
if `⟪e.1, z⟫ ≤ ⟪e.2, z⟫` for every active edge `e` of commodity `f`, `0 ≤ m₀`, and `⟪P₀, z⟫ ≤ c`,
then `⟪w, z⟫ ≤ c` for every vertex `w` incident to an active edge of `f` (or restricted to a
forward-closed subset `S` not containing `P₀`). -/
private lemma commodity_cut_forward_closed_empty {d : ℕ} {G : GSNetwork d} (hdag : IsDAG G)
    {S₀ P₀ : Rn d} {m₀ : ℝ} (hm₀ : 0 ≤ m₀) {f : (Rn d × Rn d) → ℝ}
    (hf_nn : ∀ e, 0 ≤ f e)
    (hf_div : ∀ v, (∑ e ∈ G.outEdges v, f e) - (∑ e ∈ G.inEdges v, f e) =
      (Finsupp.single S₀ m₀ - Finsupp.single P₀ m₀) v)
    (W : Rn d → Prop) (hP₀ : ¬ W P₀)
    (hclosed : ∀ e ∈ G.flow.support, 0 < f e → W e.1 → W e.2) :
    ∀ e ∈ G.flow.support, 0 < f e → ¬ W e.1 ∧ ¬ W e.2 := by
  classical
  set H : Finset (Rn d × Rn d) := G.flow.support.filter fun e => 0 < f e
  set V_H : Finset (Rn d) := H.image Prod.fst ∪ H.image Prod.snd
  suffices hno : ∀ w ∈ V_H, ¬ W w by
    intro e he hfe
    have heH : e ∈ H := Finset.mem_filter.mpr ⟨he, hfe⟩
    exact ⟨hno e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heH)),
      hno e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heH))⟩
  intro w hw hWw
  -- Walk forward inside `H` from `w`: every vertex stays in `W`, and since `G` is a DAG,
  -- we reach `u ∈ V_H` with `W u` and NO outgoing edge in `H`!
  have hwalk : ∀ (n : ℕ) (Q : List (Rn d)), Q.Nodup → (hne : Q ≠ []) →
      (∀ x ∈ Q, x ∈ V_H) →
      (∀ i (hi : i + 1 < Q.length), (Q[i], Q[i + 1]) ∈ H) →
      W (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) →
      V_H.card - Q.length ≤ n →
      ∃ u ∈ V_H, W u ∧ ∀ e ∈ H, e.1 ≠ u := by
    intro n; induction n with
    | zero =>
      intro Q hnd hne hsub hst hWlast hcard
      have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hne
      set u := Q[Q.length - 1]'(by omega)
      by_cases hex : ∃ e ∈ H, e.1 = u
      · obtain ⟨e, heH, he1⟩ := hex
        have hQ_card : Q.toFinset.card = Q.length := List.toFinset_card_of_nodup hnd
        have hQ_sub : Q.toFinset ⊆ V_H := fun x hx => hsub x (List.mem_toFinset.mp hx)
        have heq_set : Q.toFinset = V_H := Finset.eq_of_subset_of_card_le hQ_sub (by omega)
        have he2_in : e.2 ∈ Q := List.mem_toFinset.mp (heq_set.symm ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ heH))
        obtain ⟨k, hk, hQk⟩ := List.getElem_of_mem he2_in
        have hkl : k < Q.length - 1 := by
          by_contra hge; have hkeq : k = Q.length - 1 := by omega
          have h1 : Q[Q.length - 1]'(by omega) = e.2 := by rw [← hQk]; congr 1; exact hkeq.symm
          exact G.non_loop e (Finset.mem_filter.mp heH).1 (he1.trans h1)
        let C := Q.drop k
        have hClen : C.length = Q.length - k := List.length_drop
        exfalso; refine hdag C (by omega) hnd.drop fun i => ?_
        have hi : i.1 < Q.length - k := hClen ▸ i.2
        by_cases hlast : i.1 + 1 = Q.length - k
        · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
          have h1 : C.get i = e.1 := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]
            have : k + i.1 = Q.length - 1 := by omega
            simpa [this] using he1.symm
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = e.2 := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]
            have h0 : (i.1 + 1) % (Q.length - k) = 0 := by rw [← hClen, hmod]
            simpa [h0] using hQk
          rw [h1, h2]; exact (Finset.mem_filter.mp heH).1
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C.get i = Q[k + i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_drop]
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = Q[k + i.1 + 1]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_drop]; congr 1
            change k + (i.1 + 1) % C.length = k + i.1 + 1; rw [hmod]; omega
          rw [h1, h2]; exact (Finset.mem_filter.mp (hst (k + i.1) (by omega))).1
      · push Not at hex
        exact ⟨u, hsub u (List.getElem_mem _), hWlast, hex⟩
    | succ m ih =>
      intro Q hnd hne hsub hst hWlast hcard
      have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hne
      set u := Q[Q.length - 1]'(by omega)
      by_cases hex : ∃ e ∈ H, e.1 = u
      · obtain ⟨e, heH, he1⟩ := hex
        by_cases he2_in : e.2 ∈ Q
        · obtain ⟨k, hk, hQk⟩ := List.getElem_of_mem he2_in
          have hkl : k < Q.length - 1 := by
            by_contra hge; have hkeq : k = Q.length - 1 := by omega
            have h1 : Q[Q.length - 1]'(by omega) = e.2 := by rw [← hQk]; congr 1; exact hkeq.symm
            exact G.non_loop e (Finset.mem_filter.mp heH).1 (he1.trans h1)
          let C := Q.drop k
          have hClen : C.length = Q.length - k := List.length_drop
          exfalso; refine hdag C (by omega) hnd.drop fun i => ?_
          have hi : i.1 < Q.length - k := hClen ▸ i.2
          by_cases hlast : i.1 + 1 = Q.length - k
          · have hmod : (i.1 + 1) % C.length = 0 := by rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
            have h1 : C.get i = e.1 := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]
              have : k + i.1 = Q.length - 1 := by omega
              simpa [this] using he1.symm
            have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = e.2 := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]
              have h0 : (i.1 + 1) % (Q.length - k) = 0 := by rw [← hClen, hmod]
              simpa [h0] using hQk
            rw [h1, h2]; exact (Finset.mem_filter.mp heH).1
          · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : C.get i = Q[k + i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_drop]
            have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = Q[k + i.1 + 1]'(by omega) := by
              simp only [C, List.get_eq_getElem, List.getElem_drop]; congr 1
              change k + (i.1 + 1) % C.length = k + i.1 + 1; rw [hmod]; omega
            rw [h1, h2]; exact (Finset.mem_filter.mp (hst (k + i.1) (by omega))).1
        · let Q' := Q ++ [e.2]
          have hnd' : Q'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy =>
            by rw [List.mem_singleton.mp hy] at hxy; exact he2_in (hxy ▸ hx)⟩
          have hsub' : ∀ x ∈ Q', x ∈ V_H := fun x hx => by
            rcases List.mem_append.mp hx with hxQ | hxe
            · exact hsub x hxQ
            · rw [List.mem_singleton.mp hxe]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ heH)
          have hst' : ∀ i (hi : i + 1 < Q'.length), (Q'[i], Q'[i + 1]) ∈ H := by
            intro i hi
            have hlen' : Q'.length = Q.length + 1 := by simp [Q']
            by_cases hlt : i + 1 < Q.length
            · rw [show Q'[i] = Q[i]'(by omega) from List.getElem_append_left (by omega),
                show Q'[i + 1] = Q[i + 1]'hlt from List.getElem_append_left hlt]
              exact hst i hlt
            · have hi_eq : i = Q.length - 1 := by omega
              rw [show Q'[i] = u by rw [List.getElem_append_left (by omega)]; simp [u, hi_eq],
                show Q'[i + 1] = e.2 by rw [List.getElem_append_right (by omega)]; simp [show i + 1 - Q.length = 0 by omega]]
              rw [← he1]; exact heH
          have hWlast' : W (Q'[Q'.length - 1]'(by simp [Q'])) := by
            have hlast_eq : Q'[Q'.length - 1]'(by simp [Q']) = e.2 := by
              rw [List.getElem_append_right (by simp [Q'])]
              simp [Q']
            rw [hlast_eq]
            exact hclosed e (Finset.mem_filter.mp heH).1 (Finset.mem_filter.mp heH).2 (he1.symm ▸ hWlast)
          exact ih Q' hnd' (by simp [Q']) hsub' hst' hWlast' (by simp [Q']; omega)
      · push Not at hex
        exact ⟨u, hsub u (List.getElem_mem _), hWlast, hex⟩
  obtain ⟨u, huV, hWu, hu_noout⟩ := hwalk V_H.card [w] (List.nodup_singleton w) (by simp)
    (by simp [hw]) (fun i hi => by simp at hi) (by simpa using hWw) (by omega)
  have hin_pos : 0 < ∑ e ∈ G.inEdges u, f e := by
    rcases Finset.mem_union.mp huV with h1 | h2
    · obtain ⟨e, heH, he1⟩ := Finset.mem_image.mp h1
      exact absurd he1 (hu_noout e heH)
    · obtain ⟨e, heH, he2⟩ := Finset.mem_image.mp h2
      have heG := (Finset.mem_filter.mp heH).1
      have hfe := (Finset.mem_filter.mp heH).2
      exact lt_of_lt_of_le hfe (Finset.single_le_sum (fun x _ => hf_nn x) (mem_inEdges_iff.mpr ⟨heG, he2⟩))
  have hout_zero : ∑ e ∈ G.outEdges u, f e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have he' := mem_outEdges_iff.mp he
    by_contra hne0
    have hpos : 0 < f e := lt_of_le_of_ne (hf_nn e) (Ne.symm hne0)
    exact hu_noout e (Finset.mem_filter.mpr ⟨he'.1, hpos⟩) he'.2
  have hdiv := hf_div u
  rw [hout_zero, zero_sub] at hdiv
  have hu_ne_P₀ : P₀ ≠ u := fun heq => hP₀ (heq ▸ hWu)
  simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hu_ne_P₀, sub_zero] at hdiv
  have hge0 : 0 ≤ if S₀ = u then m₀ else 0 := by split_ifs <;> [exact hm₀; exact le_rfl]
  linarith

/-! ### 5. Star Network Basic Properties -/

section StarProperties

variable {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1)
variable {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
variable (hinj : Function.Injective (starVec hd p u))

private lemma neg_eLast_ne_zero {d : ℕ} (hd : 2 ≤ d) : -eLast d hd ≠ (0 : Rn d) := by
  intro h; have := congrArg norm h; simp [norm_eLast d hd] at this

private lemma starVec_ne_zero {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (i : Fin (2 * m)) : starVec hd p u i ≠ (0 : Rn d) := by
  intro h; have := congrArg norm h; simp [norm_starVec hd hm hp2 hu horth i] at this

private lemma neg_eLast_ne_starVec {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (p : ℝ)
    {u : Fin m → Rn d} (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (i : Fin (2 * m)) : -eLast d hd ≠ starVec hd p u i := by
  intro h
  have h1 : ⟪-eLast d hd, eLast d hd⟫_ℝ = -1 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow]
  have h2 : ⟪starVec hd p u i, eLast d hd⟫_ℝ = ((2 * m : ℕ) : ℝ) ^ (p - 1) :=
    inner_starVec_eLast hd p horth i
  have hpos : 0 < ((2 * m : ℕ) : ℝ) ^ (p - 1) := ck_pos hm p
  rw [h] at h1; linarith

lemma starBalance_isSingleSource {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (p : ℝ) (u : Fin m → Rn d) :
    IsSingleSource (starBalance hd p u) := by
  refine ⟨-eLast d hd, fun x hx => ?_⟩
  by_contra hne
  unfold starBalance at hx
  simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hne),
    Finsupp.finsetSum_apply, zero_sub] at hx
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hnn : 0 ≤ ∑ i : Fin (2 * m), if starVec hd p u i = x then (((2 * m : ℕ) : ℝ)⁻¹) else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  linarith

lemma starBalance_zero {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0) :
    starBalance hd p u 0 = 0 := by
  unfold starBalance
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (neg_eLast_ne_zero hd).symm,
    zero_sub, neg_eq_zero, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (starVec_ne_zero hd hm hp2 hu horth i).symm

lemma starNetwork_flow_trunk :
    (starNetwork hd hm hp2 hu horth hinj).flow (-eLast d hd, (0 : Rn d)) = 1 := by
  unfold starNetwork
  dsimp only
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply]
  have h0 : ∑ i : Fin (2 * m),
      (Finsupp.single ((0 : Rn d), starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹)) (-eLast d hd, (0 : Rn d)) = 0 :=
    Finset.sum_eq_zero fun i _ =>
      Finsupp.single_eq_of_ne (fun h => neg_eLast_ne_zero hd (congrArg Prod.fst h))
  rw [h0, add_zero]

lemma starNetwork_flow_leaf (i : Fin (2 * m)) :
    (starNetwork hd hm hp2 hu horth hinj).flow ((0 : Rn d), starVec hd p u i) =
      (((2 * m : ℕ) : ℝ)⁻¹) := by
  unfold starNetwork
  dsimp only
  rw [Finsupp.add_apply,
    Finsupp.single_eq_of_ne (fun h => neg_eLast_ne_zero hd (congrArg Prod.fst h).symm),
    zero_add, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (fun h => hji (hinj (congrArg Prod.snd h).symm))
  · intro h; exact absurd (Finset.mem_univ i) h

lemma starNetwork_support :
    (starNetwork hd hm hp2 hu horth hinj).flow.support =
      insert (-eLast d hd, (0 : Rn d))
        (Finset.univ.image fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i)) := by
  classical
  ext e
  simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  constructor
  · intro hne
    by_cases h1 : e = (-eLast d hd, (0 : Rn d))
    · exact Or.inl h1
    · right
      by_contra hall
      push Not at hall
      apply hne
      unfold starNetwork; dsimp only
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, zero_add, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (fun h => hall i h.symm)
  · rintro (rfl | ⟨i, rfl⟩)
    · rw [starNetwork_flow_trunk hd hm hp2 hu horth hinj]; norm_num
    · rw [starNetwork_flow_leaf hd hm hp2 hu horth hinj i]; positivity

lemma starNetwork_admissible :
    (starNetwork hd hm hp2 hu horth hinj).Admissible (starBalance hd p u) := by
  classical
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let T := starNetwork hd hm hp2 hu horth hinj
  change T.netFlow = starBalance hd p u
  unfold GSNetwork.netFlow
  rw [Finsupp.sum, starNetwork_support hd hm hp2 hu horth hinj]
  have hnotmem : (-eLast d hd, (0 : Rn d)) ∉
      Finset.univ.image (fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i)) := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact neg_eLast_ne_zero hd (congrArg Prod.fst hi).symm
  rw [Finset.sum_insert hnotmem, starNetwork_flow_trunk hd hm hp2 hu horth hinj]
  have hinj_e : Set.InjOn (fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i))
      ((Finset.univ : Finset (Fin (2 * m))) : Set (Fin (2 * m))) := fun i _ j _ h => hinj (congrArg Prod.snd h)
  rw [Finset.sum_image hinj_e]
  have hleaves : ∑ i : Fin (2 * m),
      (Finsupp.single (0 : Rn d) (T.flow ((0 : Rn d), starVec hd p u i)) -
        Finsupp.single (starVec hd p u i) (T.flow ((0 : Rn d), starVec hd p u i))) =
      Finsupp.single (0 : Rn d) 1 -
        ∑ i : Fin (2 * m), Finsupp.single (starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹) := by
    dsimp only [T]
    simp_rw [starNetwork_flow_leaf hd hm hp2 hu horth hinj]
    rw [Finset.sum_sub_distrib]
    congr 1
    ext x
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    split_ifs
    · exact mul_inv_cancel₀ h2m_pos.ne'
    · ring
  rw [hleaves]
  unfold starBalance
  abel

lemma starNetwork_cost :
    (starNetwork hd hm hp2 hu horth hinj).cost p = 1 + ((2 * m : ℕ) : ℝ) ^ (1 - p) := by
  classical
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let T := starNetwork hd hm hp2 hu horth hinj
  change T.cost p = _
  rw [cost_eq_sum, starNetwork_support hd hm hp2 hu horth hinj]
  have hnotmem : (-eLast d hd, (0 : Rn d)) ∉
      Finset.univ.image (fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i)) := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact neg_eLast_ne_zero hd (congrArg Prod.fst hi).symm
  rw [Finset.sum_insert hnotmem, starNetwork_flow_trunk hd hm hp2 hu horth hinj]
  have hdist_trunk : dist (-eLast d hd) (0 : Rn d) = 1 := by
    rw [dist_zero_right, norm_neg, norm_eLast d hd]
  have hinj_e : Set.InjOn (fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i))
      ((Finset.univ : Finset (Fin (2 * m))) : Set (Fin (2 * m))) := fun i _ j _ h => hinj (congrArg Prod.snd h)
  rw [hdist_trunk, Real.one_rpow, mul_one, Finset.sum_image hinj_e]
  have hterm : ∀ i : Fin (2 * m),
      dist (0 : Rn d) (starVec hd p u i) * (T.flow ((0 : Rn d), starVec hd p u i)) ^ p =
      (((2 * m : ℕ) : ℝ)⁻¹) ^ p := fun i => by
    rw [dist_zero_left, norm_starVec hd hm hp2 hu horth i, one_mul,
      starNetwork_flow_leaf hd hm hp2 hu horth hinj i]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Real.inv_rpow h2m_pos.le, Real.rpow_sub h2m_pos, Real.rpow_one, div_eq_mul_inv]

lemma starNetwork_deg :
    (starNetwork hd hm hp2 hu horth hinj).deg 0 = 2 * m + 1 := by
  classical
  let T := starNetwork hd hm hp2 hu horth hinj
  change T.inDeg 0 + T.outDeg 0 = 2 * m + 1
  have hin : T.inEdges 0 = {(-eLast d hd, (0 : Rn d))} := by
    ext e
    dsimp only [T]
    simp only [mem_inEdges_iff, starNetwork_support hd hm hp2 hu horth hinj, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, he2⟩
      · rfl
      · exact absurd he2 (starVec_ne_zero hd hm hp2 hu horth i)
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  have hout : T.outEdges 0 =
      Finset.univ.image fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i) := by
    ext e
    dsimp only [T]
    simp only [mem_outEdges_iff, starNetwork_support hd hm hp2 hu horth hinj, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, he1⟩
      · exact absurd he1 (neg_eLast_ne_zero hd)
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, rfl⟩
  have hinj_e : Set.InjOn (fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i))
      ((Finset.univ : Finset (Fin (2 * m))) : Set (Fin (2 * m))) := fun i _ j _ h => hinj (congrArg Prod.snd h)
  unfold GSNetwork.inDeg GSNetwork.outDeg
  rw [hin, hout, Finset.card_singleton, Finset.card_image_of_injOn hinj_e, Finset.card_univ,
    Fintype.card_fin]
  omega

lemma starNetwork_isBranchingPoint :
    IsBranchingPoint (starNetwork hd hm hp2 hu horth hinj) (starBalance hd p u) 0 := by
  refine ⟨starBalance_zero hd hm hp2 hu horth, ?_⟩
  rw [starNetwork_deg hd hm hp2 hu horth hinj]; omega

lemma starNetwork_hasEqualOutMasses :
    HasEqualOutMasses (starNetwork hd hm hp2 hu horth hinj) 0 := by
  classical
  intro e₁ he₁ e₂ he₂
  have h1 := mem_outEdges_iff.mp he₁
  have h2 := mem_outEdges_iff.mp he₂
  rw [starNetwork_support hd hm hp2 hu horth hinj] at h1 h2
  have hex : ∀ e, e ∈ insert (-eLast d hd, (0 : Rn d))
      (Finset.univ.image fun i : Fin (2 * m) => ((0 : Rn d), starVec hd p u i)) → e.1 = 0 →
      ∃ i : Fin (2 * m), e = ((0 : Rn d), starVec hd p u i) := by
    intro e he he1
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | ⟨i, rfl⟩
    · exact absurd he1 (neg_eLast_ne_zero hd)
    · exact ⟨i, rfl⟩
  obtain ⟨i₁, rfl⟩ := hex e₁ h1.1 h1.2
  obtain ⟨i₂, rfl⟩ := hex e₂ h2.1 h2.2
  rw [starNetwork_flow_leaf hd hm hp2 hu horth hinj i₁,
    starNetwork_flow_leaf hd hm hp2 hu horth hinj i₂]

end StarProperties

/-! ### 6. Commodity Telescoping, Cut Balance, and Lemma 3(2) Unique Global Optimality -/

/-- Exact vector-displacement telescoping of a single commodity flow:
`∑_{e ∈ E} f(e) * ⟪w, e.2 - e.1⟫ = m₀ * ⟪w, P₀ - S₀⟫`. -/
private lemma commodity_displacement {d : ℕ} {G : GSNetwork d}
    {S₀ P₀ : Rn d} {m₀ : ℝ} {f : (Rn d × Rn d) → ℝ}
    (hf_div : ∀ v, (∑ e ∈ G.outEdges v, f e) - (∑ e ∈ G.inEdges v, f e) =
      (Finsupp.single S₀ m₀ - Finsupp.single P₀ m₀) v)
    (w : Rn d) :
    ∑ e ∈ G.flow.support, f e * ⟪w, e.2 - e.1⟫_ℝ = m₀ * ⟪w, P₀ - S₀⟫_ℝ := by
  classical
  let V : Finset (Rn d) := G.vertices ∪ {S₀, P₀}
  have hS₀V : S₀ ∈ V := Finset.mem_union_right _ (by simp)
  have hP₀V : P₀ ∈ V := Finset.mem_union_right _ (by simp)
  have h1 : ∑ e ∈ G.flow.support, f e * ⟪w, e.1⟫_ℝ =
      ∑ v ∈ V, (∑ e ∈ G.outEdges v, f e) * ⟪w, v⟫_ℝ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := V)
      (fun e he => Finset.mem_union_left _ (fst_mem_vertices he))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    have hfilt : G.flow.support.filter (fun e => e.1 = v) = G.outEdges v := by
      ext e; simp [mem_outEdges_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun e he => by rw [(mem_outEdges_iff.mp he).2]
  have h2 : ∑ e ∈ G.flow.support, f e * ⟪w, e.2⟫_ℝ =
      ∑ v ∈ V, (∑ e ∈ G.inEdges v, f e) * ⟪w, v⟫_ℝ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := V)
      (fun e he => Finset.mem_union_left _ (snd_mem_vertices he))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    have hfilt : G.flow.support.filter (fun e => e.2 = v) = G.inEdges v := by
      ext e; simp [mem_inEdges_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun e he => by rw [(mem_inEdges_iff.mp he).2]
  have hsplit : ∑ e ∈ G.flow.support, f e * ⟪w, e.2 - e.1⟫_ℝ =
      (∑ e ∈ G.flow.support, f e * ⟪w, e.2⟫_ℝ) - (∑ e ∈ G.flow.support, f e * ⟪w, e.1⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by rw [inner_sub_right]; ring
  rw [hsplit, h2, h1, ← Finset.sum_sub_distrib]
  have hsub : ∑ v ∈ V, ((∑ e ∈ G.inEdges v, f e) * ⟪w, v⟫_ℝ - (∑ e ∈ G.outEdges v, f e) * ⟪w, v⟫_ℝ) =
      ∑ v ∈ V, ((Finsupp.single P₀ m₀) v * ⟪w, v⟫_ℝ - (Finsupp.single S₀ m₀) v * ⟪w, v⟫_ℝ) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hd := hf_div v
    simp only [Finsupp.sub_apply] at hd
    linarith [show ((∑ e ∈ G.inEdges v, f e) - (∑ e ∈ G.outEdges v, f e)) * ⟪w, v⟫_ℝ =
      ((Finsupp.single P₀ m₀) v - (Finsupp.single S₀ m₀) v) * ⟪w, v⟫_ℝ by
      congr 1; linarith]
  rw [hsub, Finset.sum_sub_distrib]
  have hP : ∑ v ∈ V, (Finsupp.single P₀ m₀) v * ⟪w, v⟫_ℝ = m₀ * ⟪w, P₀⟫_ℝ := by
    rw [Finset.sum_eq_single P₀]
    · simp
    · intro v _ hv; simp [Finsupp.single_eq_of_ne hv]
    · intro h; exact absurd hP₀V h
  have hS : ∑ v ∈ V, (Finsupp.single S₀ m₀) v * ⟪w, v⟫_ℝ = m₀ * ⟪w, S₀⟫_ℝ := by
    rw [Finset.sum_eq_single S₀]
    · simp
    · intro v _ hv; simp [Finsupp.single_eq_of_ne hv]
    · intro h; exact absurd hS₀V h
  rw [hP, hS, inner_sub_right]; ring

/-- Graph-cut balance identity for any vertex predicate `Q`:
`(flow crossing out of Q) - (flow crossing into Q) = m₀ * (1_{Q S₀} - 1_{Q P₀})`. -/
private lemma commodity_cut_sum {d : ℕ} {G : GSNetwork d}
    {S₀ P₀ : Rn d} {m₀ : ℝ} {f : (Rn d × Rn d) → ℝ}
    (hf_div : ∀ v, (∑ e ∈ G.outEdges v, f e) - (∑ e ∈ G.inEdges v, f e) =
      (Finsupp.single S₀ m₀ - Finsupp.single P₀ m₀) v)
    (Q : Rn d → Prop) [DecidablePred Q] :
    (∑ e ∈ G.flow.support.filter (fun e => Q e.1 ∧ ¬ Q e.2), f e) -
    (∑ e ∈ G.flow.support.filter (fun e => ¬ Q e.1 ∧ Q e.2), f e) =
    (if Q S₀ then m₀ else 0) - (if Q P₀ then m₀ else 0) := by
  classical
  let V : Finset (Rn d) := G.vertices ∪ {S₀, P₀}
  let A : Finset (Rn d) := V.filter Q
  have hS₀V : S₀ ∈ V := Finset.mem_union_right _ (by simp)
  have hP₀V : P₀ ∈ V := Finset.mem_union_right _ (by simp)
  have houtA : ∑ v ∈ A, ∑ e ∈ G.outEdges v, f e =
      ∑ e ∈ G.flow.support.filter (fun e => Q e.1), f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := A)
      (fun e he => Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (fst_mem_vertices (Finset.mem_filter.mp he).1),
          (Finset.mem_filter.mp he).2⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hQv : Q v := (Finset.mem_filter.mp hv).2
    congr 1; ext e
    simp only [Finset.mem_filter, mem_outEdges_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ hQv⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hinA : ∑ v ∈ A, ∑ e ∈ G.inEdges v, f e =
      ∑ e ∈ G.flow.support.filter (fun e => Q e.2), f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := A)
      (fun e he => Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (snd_mem_vertices (Finset.mem_filter.mp he).1),
          (Finset.mem_filter.mp he).2⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hQv : Q v := (Finset.mem_filter.mp hv).2
    congr 1; ext e
    simp only [Finset.mem_filter, mem_inEdges_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ hQv⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hsplit1 : ∑ e ∈ G.flow.support.filter (fun e => Q e.1), f e =
      (∑ e ∈ G.flow.support.filter (fun e => Q e.1 ∧ Q e.2), f e) +
      (∑ e ∈ G.flow.support.filter (fun e => Q e.1 ∧ ¬ Q e.2), f e) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun e : Rn d × Rn d => Q e.2)]
    congr 1 <;> (congr 1; ext e; simp only [Finset.mem_filter]; tauto)
  have hsplit2 : ∑ e ∈ G.flow.support.filter (fun e => Q e.2), f e =
      (∑ e ∈ G.flow.support.filter (fun e => Q e.1 ∧ Q e.2), f e) +
      (∑ e ∈ G.flow.support.filter (fun e => ¬ Q e.1 ∧ Q e.2), f e) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun e : Rn d × Rn d => Q e.1)]
    congr 1 <;> (congr 1; ext e; simp only [Finset.mem_filter]; tauto)
  have hsum_div : (∑ v ∈ A, ∑ e ∈ G.outEdges v, f e) - (∑ v ∈ A, ∑ e ∈ G.inEdges v, f e) =
      (if Q S₀ then m₀ else 0) - (if Q P₀ then m₀ else 0) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun v _ => (hf_div v).trans (Finsupp.sub_apply _ _ v),
      Finset.sum_sub_distrib]
    congr 1
    · by_cases hS : Q S₀
      · rw [if_pos hS, Finset.sum_eq_single S₀]
        · simp
        · intro v _ hv; exact Finsupp.single_eq_of_ne hv
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hS₀V, hS⟩) h
      · rw [if_neg hS]
        refine Finset.sum_eq_zero fun v hv => ?_
        exact Finsupp.single_eq_of_ne (fun heq => hS (heq ▸ (Finset.mem_filter.mp hv).2))
    · by_cases hP : Q P₀
      · rw [if_pos hP, Finset.sum_eq_single P₀]
        · simp
        · intro v _ hv; exact Finsupp.single_eq_of_ne hv
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hP₀V, hP⟩) h
      · rw [if_neg hP]
        refine Finset.sum_eq_zero fun v hv => ?_
        exact Finsupp.single_eq_of_ne (fun heq => hP (heq ▸ (Finset.mem_filter.mp hv).2))
  rw [houtA, hinA, hsplit1, hsplit2] at hsum_div
  linarith

/-- Cauchy–Schwarz equality in `ℝ^d`: if `‖a‖ = 1` and `⟪a, b⟫ = ‖b‖`, then `b = ‖b‖ • a`. -/
private lemma eq_norm_smul_of_inner_eq_norm {d : ℕ} {a b : Rn d}
    (ha : ‖a‖ = 1) (h : ⟪a, b⟫_ℝ = ‖b‖) : b = ‖b‖ • a := by
  have hsq : ‖b - ‖b‖ • a‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg b), ha, mul_one,
      real_inner_smul_right, real_inner_comm a b, h]
    ring
  have h0 : ‖b - ‖b‖ • a‖ = 0 := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Extensionality for `GSNetwork`. -/
private lemma GSNetwork.ext_flow {d : ℕ} {G₁ G₂ : GSNetwork d} (h : G₁.flow = G₂.flow) : G₁ = G₂ := by
  cases G₁; cases G₂; congr

/-- Step (8)–(9) of Lemma 3(2): if a cost-minimal DAG `G` has the exact commodity/geometric
structure of `T = starNetwork` and no degree-2 internal vertices, then `G = T` identically. -/
private lemma calibration_star_eq_of_no_deg2 {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {p : ℝ} (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (hinj : Function.Injective (starVec hd p u))
    (G : GSNetwork d)
    (hGadm : G.Admissible (starBalance hd p u))
    (hGeq : G.cost p = (starNetwork hd hm hp2 hu horth hinj).cost p)
    (f : Fin (2 * m) → (Rn d × Rn d) → ℝ)
    (hf_nn : ∀ i e, 0 ≤ f i e)
    (hf_sum : ∀ e ∈ G.flow.support, ∑ i : Fin (2 * m), f i e = G.flow e)
    (hf_div : ∀ i x, (∑ e ∈ G.outEdges x, f i e) - (∑ e ∈ G.inEdges x, f i e) =
      (Finsupp.single (-eLast d hd) (((2 * m : ℕ) : ℝ)⁻¹) -
        Finsupp.single (starVec hd p u i) (((2 * m : ℕ) : ℝ)⁻¹)) x)
    (hedge_class : ∀ e ∈ G.flow.support,
      ((∀ i, f i e = (((2 * m : ℕ) : ℝ)⁻¹)) ∧ G.flow e = 1 ∧
        e.2 - e.1 = ‖e.2 - e.1‖ • eLast d hd) ∨
      (∃ i₀ : Fin (2 * m), f i₀ e = (((2 * m : ℕ) : ℝ)⁻¹) ∧ (∀ j, j ≠ i₀ → f j e = 0) ∧
        G.flow e = (((2 * m : ℕ) : ℝ)⁻¹) ∧ e.2 - e.1 = ‖e.2 - e.1‖ • starVec hd p u i₀))
    (htrunk_geom : ∀ e ∈ G.flow.support, (∀ i, f i e = (((2 * m : ℕ) : ℝ)⁻¹)) →
      e.1 = ⟪e.1, eLast d hd⟫_ℝ • eLast d hd ∧ e.2 = ⟪e.2, eLast d hd⟫_ℝ • eLast d hd ∧
      -1 ≤ ⟪e.1, eLast d hd⟫_ℝ ∧ ⟪e.1, eLast d hd⟫_ℝ < ⟪e.2, eLast d hd⟫_ℝ ∧
      ⟪e.2, eLast d hd⟫_ℝ ≤ 0)
    (hleaf_geom : ∀ (i : Fin (2 * m)) (e : Rn d × Rn d), e ∈ G.flow.support →
      f i e = (((2 * m : ℕ) : ℝ)⁻¹) → (∀ j, j ≠ i → f j e = 0) →
      e.1 = ⟪e.1, starVec hd p u i⟫_ℝ • starVec hd p u i ∧
      e.2 = ⟪e.2, starVec hd p u i⟫_ℝ • starVec hd p u i ∧
      0 ≤ ⟪e.1, starVec hd p u i⟫_ℝ ∧
      ⟪e.1, starVec hd p u i⟫_ℝ < ⟪e.2, starVec hd p u i⟫_ℝ ∧
      ⟪e.2, starVec hd p u i⟫_ℝ ≤ 1)
    (leaf0 : Fin (2 * m) → Rn d × Rn d)
    (hleaf0_prop : ∀ i, leaf0 i ∈ G.outEdges 0 ∧ f i (leaf0 i) = (((2 * m : ℕ) : ℝ)⁻¹) ∧
      (∀ j, j ≠ i → f j (leaf0 i) = 0))
    (hin0_trunk : ∀ e ∈ G.inEdges 0, (∀ i, f i e = (((2 * m : ℕ) : ℝ)⁻¹)) ∧ G.flow e = 1)
    (hinDeg0 : G.inDeg 0 = 1)
    (hno2 : ∀ v : Rn d, starBalance hd p u v = 0 → G.deg v ≠ 2) :
    G = starNetwork hd hm hp2 hu horth hinj := by
  classical
  let k : ℕ := 2 * m
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let S₀ : Rn d := -eLast d hd
  let v : Fin k → Rn d := starVec hd p u
  let T : GSNetwork d := starNetwork hd hm hp2 hu horth hinj
  let μ : Rn d →₀ ℝ := starBalance hd p u
  have hv_norm : ∀ i, ‖v i‖ = 1 := norm_starVec hd hm hp2 hu horth
  set ck : ℝ := (k : ℝ) ^ (p - 1)
  have hck0 : 0 < ck := ck_pos hm p
  have hact_class : ∀ i (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      ((∀ j, f j e = (k : ℝ)⁻¹) ∧ G.flow e = 1 ∧ e.2 - e.1 = ‖e.2 - e.1‖ • eLast d hd) ∨
      (f i e = (k : ℝ)⁻¹ ∧ (∀ j, j ≠ i → f j e = 0) ∧ G.flow e = (k : ℝ)⁻¹ ∧
        e.2 - e.1 = ‖e.2 - e.1‖ • v i) := by
    intro i e he hfe
    rcases hedge_class e he with htr | ⟨i₀, hi₀, hfj, hfl, hdir⟩
    · exact Or.inl htr
    · have hii₀ : i = i₀ := by by_contra hne; linarith [hfj i hne]
      subst hii₀; exact Or.inr ⟨hi₀, hfj, hfl, hdir⟩
  -- First: unique trunk edge `e_tr ∈ G.inEdges 0` must be `(-eLast, 0)`!
  obtain ⟨e_tr, he_tr_set⟩ := Finset.card_eq_one.mp hinDeg0
  have he_tr_in : e_tr ∈ G.inEdges 0 := he_tr_set ▸ Finset.mem_singleton_self e_tr
  have he_tr_G : e_tr ∈ G.flow.support := (mem_inEdges_iff.mp he_tr_in).1
  have he_tr_2 : e_tr.2 = 0 := (mem_inEdges_iff.mp he_tr_in).2
  have he_tr_all : ∀ i, f i e_tr = (k : ℝ)⁻¹ := (hin0_trunk e_tr he_tr_in).1
  have he_tr_flow : G.flow e_tr = 1 := (hin0_trunk e_tr he_tr_in).2
  have he_tr_geom := htrunk_geom e_tr he_tr_G he_tr_all
  have htrunk_eq : e_tr = (-eLast d hd, (0 : Rn d)) := by
    have ht1_eq : ⟪e_tr.1, eLast d hd⟫_ℝ = -1 := by
      by_contra hne
      set t₁ : ℝ := ⟪e_tr.1, eLast d hd⟫_ℝ
      have ht1_gt : -1 < t₁ := lt_of_le_of_ne he_tr_geom.2.2.1 (Ne.symm hne)
      have ht1_lt0 : t₁ < 0 := by
        have h20 : ⟪e_tr.2, eLast d hd⟫_ℝ = 0 := by rw [he_tr_2, inner_zero_left]
        linarith [he_tr_geom.2.2.2.1]
      set w : Rn d := e_tr.1
      have hμw : μ w = 0 := by
        have hw_ne_S0 : -eLast d hd ≠ w := fun h => by
          have : ⟪-eLast d hd, eLast d hd⟫_ℝ = t₁ := h ▸ rfl
          rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow] at this
          linarith
        have hw_ne_v : ∀ i : Fin k, starVec hd p u i ≠ w := fun i h => by
          have : ⟪starVec hd p u i, eLast d hd⟫_ℝ = t₁ := h ▸ rfl
          rw [inner_starVec_eLast hd p horth i] at this; linarith [hck0]
        unfold μ starBalance
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hw_ne_S0,
          Finsupp.finsetSum_apply, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => if_neg (hw_ne_v i)
      have hw_inc_trunk : ∀ e ∈ G.flow.support, (e.1 = w ∨ e.2 = w) →
          (∀ i, f i e = (k : ℝ)⁻¹) ∧ G.flow e = 1 := by
        intro e he hinc
        rcases hedge_class e he with ⟨hall, hfl, _⟩ | ⟨i₀, hi₀, hfj, _, _⟩
        · exact ⟨hall, hfl⟩
        · exfalso
          have hlf := hleaf_geom i₀ e he hi₀ hfj
          have hwe : 0 ≤ ⟪w, eLast d hd⟫_ℝ := by
            rcases hinc with h1 | h2
            · rw [← h1, hlf.1, real_inner_smul_left, inner_starVec_eLast hd p horth i₀]
              exact mul_nonneg hlf.2.2.1 hck0.le
            · rw [← h2, hlf.2.1, real_inner_smul_left, inner_starVec_eLast hd p horth i₀]
              exact mul_nonneg (by linarith [hlf.2.2.1, hlf.2.2.2.1]) hck0.le
          linarith
      let i₀ : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hk2⟩
      let Qw : Rn d → Prop := fun x => ⟪x, eLast d hd⟫_ℝ ≤ t₁
      have hcutw := commodity_cut_sum (hf_div i₀) Qw
      have hQS0 : Qw S₀ := by
        dsimp only [Qw, S₀]
        rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow]; linarith
      have hQP0 : ¬ Qw (v i₀) := by
        dsimp only [Qw]; rw [inner_starVec_eLast hd p horth i₀]; linarith [hck0]
      rw [if_pos hQS0, if_neg hQP0, sub_zero] at hcutw
      have hbackw : ∑ e ∈ G.flow.support.filter (fun e => ¬ Qw e.1 ∧ Qw e.2), f i₀ e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        obtain ⟨heG, hnq1, hq2⟩ := Finset.mem_filter.mp he
        by_contra hnz
        have hfe : 0 < f i₀ e := lt_of_le_of_ne (hf_nn i₀ e) (Ne.symm hnz)
        have hstep_le : ⟪e.1, eLast d hd⟫_ℝ ≤ ⟪e.2, eLast d hd⟫_ℝ := by
          rcases hact_class i₀ e heG hfe with ⟨hall, _, _⟩ | ⟨hfi, hfj, _, _⟩
          · exact (htrunk_geom e heG hall).2.2.2.1.le
          · have hlf := hleaf_geom i₀ e heG hfi hfj
            rw [hlf.1, hlf.2.1, real_inner_smul_left, real_inner_smul_left,
              inner_starVec_eLast hd p horth i₀]
            exact mul_le_mul_of_nonneg_right hlf.2.2.2.1.le hck0.le
        dsimp only [Qw] at hnq1 hq2; linarith
      rw [hbackw, sub_zero] at hcutw
      have houtw_sub : G.outEdges w ⊆ G.flow.support.filter (fun e => Qw e.1 ∧ ¬ Qw e.2) := by
        intro e he
        obtain ⟨heG, he1⟩ := mem_outEdges_iff.mp he
        have htr := htrunk_geom e heG (hw_inc_trunk e heG (Or.inl he1)).1
        refine Finset.mem_filter.mpr ⟨heG, ?_, ?_⟩
        · dsimp only [Qw]; rw [he1]
        · dsimp only [Qw]; rw [he1] at htr; linarith [htr.2.2.2.1]
      have houtw_le : ((G.outEdges w).card : ℝ) * (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
        have hsum_w : ∑ e ∈ G.outEdges w, f i₀ e = ((G.outEdges w).card : ℝ) * (k : ℝ)⁻¹ := by
          have : ∑ e ∈ G.outEdges w, f i₀ e = ∑ _e ∈ G.outEdges w, ((k : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun e he =>
              (hw_inc_trunk e (mem_outEdges_iff.mp he).1 (Or.inl (mem_outEdges_iff.mp he).2)).1 i₀
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [← hsum_w, ← hcutw]
        exact Finset.sum_le_sum_of_subset_of_nonneg houtw_sub fun e _ _ => hf_nn i₀ e
      have houtw_card_le1 : (G.outEdges w).card ≤ 1 := by
        have hle1 : ((G.outEdges w).card : ℝ) ≤ 1 :=
          le_of_mul_le_mul_right (by simpa using houtw_le) (inv_pos.mpr hk_pos)
        exact_mod_cast hle1
      have houtw_pos : 1 ≤ (G.outEdges w).card :=
        Finset.one_le_card.mpr ⟨e_tr, mem_outEdges_iff.mpr ⟨he_tr_G, rfl⟩⟩
      have houtw_eq1 : (G.outEdges w).card = 1 := by omega
      have hnetw : G.netFlow w = 0 := by rw [hGadm]; exact hμw
      rw [netFlow_apply] at hnetw
      have houtS : ∑ e ∈ G.outEdges w, G.flow e = (G.outEdges w).card := by
        rw [Finset.sum_congr rfl fun e he =>
          (hw_inc_trunk e (mem_outEdges_iff.mp he).1 (Or.inl (mem_outEdges_iff.mp he).2)).2]; simp
      have hinS : ∑ e ∈ G.inEdges w, G.flow e = (G.inEdges w).card := by
        rw [Finset.sum_congr rfl fun e he =>
          (hw_inc_trunk e (mem_inEdges_iff.mp he).1 (Or.inr (mem_inEdges_iff.mp he).2)).2]; simp
      have hinw_eq1 : (G.inEdges w).card = 1 := by
        have : ((G.inEdges w).card : ℝ) = ((G.outEdges w).card : ℝ) := by linarith
        have hnat : (G.inEdges w).card = (G.outEdges w).card := by exact_mod_cast this
        omega
      exact hno2 w hμw (by unfold GSNetwork.deg GSNetwork.inDeg GSNetwork.outDeg; omega)
    exact Prod.ext (by rw [he_tr_geom.1, ht1_eq, neg_one_smul]) he_tr_2
  have htrunk_mem : (-eLast d hd, (0 : Rn d)) ∈ G.flow.support := htrunk_eq ▸ he_tr_G
  have htrunk_fl : G.flow (-eLast d hd, (0 : Rn d)) = 1 := htrunk_eq ▸ he_tr_flow
  -- Second: for each `i : Fin k`, the unique leaf-`i` edge `leaf0 i ∈ G.outEdges 0` must be `(0, v i)`!
  have hleaf_mem_and_fl : ∀ i : Fin k,
      ((0 : Rn d), v i) ∈ G.flow.support ∧ G.flow ((0 : Rn d), v i) = (k : ℝ)⁻¹ := by
    intro i
    set ei := leaf0 i
    have hei_out : ei ∈ G.outEdges 0 := (hleaf0_prop i).1
    have hei_G : ei ∈ G.flow.support := (mem_outEdges_iff.mp hei_out).1
    have hei_1 : ei.1 = 0 := (mem_outEdges_iff.mp hei_out).2
    have hei_fi : f i ei = (k : ℝ)⁻¹ := (hleaf0_prop i).2.1
    have hei_fj : ∀ j, j ≠ i → f j ei = 0 := (hleaf0_prop i).2.2
    have hei_flow : G.flow ei = (k : ℝ)⁻¹ := by
      rw [← hf_sum ei hei_G, Finset.sum_eq_single i]
      · exact hei_fi
      · intro j _ hji; exact hei_fj j hji
      · intro h; exact absurd (Finset.mem_univ i) h
    have hei_geom := hleaf_geom i ei hei_G hei_fi hei_fj
    have hlam2_eq1 : ⟪ei.2, v i⟫_ℝ = 1 := by
      by_contra hne
      set lam₂ : ℝ := ⟪ei.2, v i⟫_ℝ
      have hlam2_pos : 0 < lam₂ := by
        have h10 : ⟪ei.1, v i⟫_ℝ = 0 := by rw [hei_1, inner_zero_left]
        linarith [hei_geom.2.2.2.1]
      have hlam2_lt1 : lam₂ < 1 := lt_of_le_of_ne hei_geom.2.2.2.2 hne
      set w : Rn d := ei.2
      have hw_ray : w = lam₂ • v i := hei_geom.2.1
      have hw_norm : ‖w‖ = lam₂ := by
        rw [hw_ray, norm_smul, Real.norm_eq_abs, abs_of_pos hlam2_pos, hv_norm i, mul_one]
      have hμw : μ w = 0 := by
        have hw_ne_S0 : -eLast d hd ≠ w := fun h => by
          have := congrArg norm h
          rw [hw_norm, norm_neg, norm_eLast d hd] at this; linarith
        have hw_ne_v : ∀ j : Fin k, starVec hd p u j ≠ w := fun j h => by
          have := congrArg norm h
          rw [hv_norm j, hw_norm] at this; linarith
        unfold μ starBalance
        simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg hw_ne_S0,
          Finsupp.finsetSum_apply, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j _ => if_neg (hw_ne_v j)
      have hw_inc_leaf : ∀ e ∈ G.flow.support, (e.1 = w ∨ e.2 = w) →
          f i e = (k : ℝ)⁻¹ ∧ G.flow e = (k : ℝ)⁻¹ := by
        intro e he hinc
        rcases hedge_class e he with ⟨hall, _, _⟩ | ⟨j₀, hj₀, hfj₀, hfl, _⟩
        · exfalso
          have htr := htrunk_geom e he hall
          have hwe : ⟪w, eLast d hd⟫_ℝ ≤ 0 := by
            rcases hinc with h1 | h2
            · linarith [h1 ▸ htr.2.2.2.1, htr.2.2.2.2]
            · exact h2 ▸ htr.2.2.2.2
          rw [hw_ray, real_inner_smul_left, inner_starVec_eLast hd p horth i] at hwe
          linarith [mul_pos hlam2_pos hck0]
        · have hlf := hleaf_geom j₀ e he hj₀ hfj₀
          have hj_eq : j₀ = i := by
            have hw_eq : ∃ μ₀ : ℝ, 0 ≤ μ₀ ∧ w = μ₀ • v j₀ := by
              rcases hinc with h1 | h2
              · exact ⟨⟪e.1, v j₀⟫_ℝ, hlf.2.2.1, h1 ▸ hlf.1⟩
              · exact ⟨⟪e.2, v j₀⟫_ℝ, by linarith [hlf.2.2.1, hlf.2.2.2.1], h2 ▸ hlf.2.1⟩
            obtain ⟨μ₀, hμ₀, hμ_eq⟩ := hw_eq
            have hμ_val : μ₀ = lam₂ := by
              have := congrArg norm hμ_eq
              rw [hw_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ₀, hv_norm j₀, mul_one] at this
              exact this.symm
            rw [hw_ray, hμ_val] at hμ_eq
            have hsub : lam₂ • (v j₀ - v i) = 0 := by rw [smul_sub, sub_eq_zero]; exact hμ_eq.symm
            exact hinj (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hlam2_pos.ne'))
          subst hj_eq
          exact ⟨hj₀, hfl⟩
      let Qw : Rn d → Prop := fun x => ⟪x, v i⟫_ℝ < lam₂
      have hcutw := commodity_cut_sum (hf_div i) Qw
      have hQS0 : Qw S₀ := by
        dsimp only [Qw, S₀]
        rw [inner_neg_left, real_inner_comm, inner_starVec_eLast hd p horth i]; linarith [hck0]
      have hQP0 : ¬ Qw (v i) := by
        dsimp only [Qw]; rw [real_inner_self_eq_norm_sq, hv_norm i, one_pow]; linarith
      rw [if_pos hQS0, if_neg hQP0, sub_zero] at hcutw
      have hbackw : ∑ e ∈ G.flow.support.filter (fun e => ¬ Qw e.1 ∧ Qw e.2), f i e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        obtain ⟨heG, hnq1, hq2⟩ := Finset.mem_filter.mp he
        by_contra hnz
        have hfe : 0 < f i e := lt_of_le_of_ne (hf_nn i e) (Ne.symm hnz)
        have hstep_le : ⟪e.1, v i⟫_ℝ ≤ ⟪e.2, v i⟫_ℝ := by
          rcases hact_class i e heG hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
          · have hsub : ⟪e.2 - e.1, v i⟫_ℝ = ‖e.2 - e.1‖ * ck := by
              conv_lhs => rw [hdir]
              rw [real_inner_smul_left, real_inner_comm, inner_starVec_eLast hd p horth i]
            rw [inner_sub_left] at hsub; nlinarith [norm_nonneg (e.2 - e.1)]
          · have hsub : ⟪e.2 - e.1, v i⟫_ℝ = ‖e.2 - e.1‖ := by
              conv_lhs => rw [hdir]
              rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm i, one_pow, mul_one]
            rw [inner_sub_left] at hsub; linarith [norm_nonneg (e.2 - e.1)]
        dsimp only [Qw] at hnq1 hq2; linarith
      rw [hbackw, sub_zero] at hcutw
      have hinw_sub : G.inEdges w ⊆ G.flow.support.filter (fun e => Qw e.1 ∧ ¬ Qw e.2) := by
        intro e he
        obtain ⟨heG, he2⟩ := mem_inEdges_iff.mp he
        have he_fi := (hw_inc_leaf e heG (Or.inr he2)).1
        have he_fj : ∀ j, j ≠ i → f j e = 0 := by
          intro j hji
          rcases hedge_class e heG with ⟨hall, _, _⟩ | ⟨j₀, _, hfj₀, _, _⟩
          · exfalso
            have htr := htrunk_geom e heG hall
            have hwe : ⟪w, eLast d hd⟫_ℝ ≤ 0 := he2 ▸ htr.2.2.2.2
            rw [hw_ray, real_inner_smul_left, inner_starVec_eLast hd p horth i] at hwe
            linarith [mul_pos hlam2_pos hck0]
          · have hji0 : i = j₀ := by
              by_contra hneq; linarith [hfj₀ i hneq, inv_pos.mpr hk_pos]
            subst hji0; exact hfj₀ j hji
        have hlf := hleaf_geom i e heG he_fi he_fj
        refine Finset.mem_filter.mpr ⟨heG, ?_, ?_⟩
        · dsimp only [Qw]; rw [he2] at hlf; exact hlf.2.2.2.1
        · dsimp only [Qw]; rw [he2]; exact lt_irrefl _
      have hinw_le : ((G.inEdges w).card : ℝ) * (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
        have hsum_w : ∑ e ∈ G.inEdges w, f i e = ((G.inEdges w).card : ℝ) * (k : ℝ)⁻¹ := by
          have : ∑ e ∈ G.inEdges w, f i e = ∑ _e ∈ G.inEdges w, ((k : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun e he =>
              (hw_inc_leaf e (mem_inEdges_iff.mp he).1 (Or.inr (mem_inEdges_iff.mp he).2)).1
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [← hsum_w, ← hcutw]
        exact Finset.sum_le_sum_of_subset_of_nonneg hinw_sub fun e _ _ => hf_nn i e
      have hinw_card_le1 : (G.inEdges w).card ≤ 1 := by
        have hle1 : ((G.inEdges w).card : ℝ) ≤ 1 :=
          le_of_mul_le_mul_right (by simpa using hinw_le) (inv_pos.mpr hk_pos)
        exact_mod_cast hle1
      have hinw_pos : 1 ≤ (G.inEdges w).card :=
        Finset.one_le_card.mpr ⟨ei, mem_inEdges_iff.mpr ⟨hei_G, rfl⟩⟩
      have hinw_eq1 : (G.inEdges w).card = 1 := by omega
      have hnetw : G.netFlow w = 0 := by rw [hGadm]; exact hμw
      rw [netFlow_apply] at hnetw
      have houtS : ∑ e ∈ G.outEdges w, G.flow e = ((G.outEdges w).card : ℝ) * (k : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl fun e he =>
          (hw_inc_leaf e (mem_outEdges_iff.mp he).1 (Or.inl (mem_outEdges_iff.mp he).2)).2,
          Finset.sum_const, nsmul_eq_mul]
      have hinS : ∑ e ∈ G.inEdges w, G.flow e = ((G.inEdges w).card : ℝ) * (k : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl fun e he =>
          (hw_inc_leaf e (mem_inEdges_iff.mp he).1 (Or.inr (mem_inEdges_iff.mp he).2)).2,
          Finset.sum_const, nsmul_eq_mul]
      have houtw_eq1 : (G.outEdges w).card = 1 := by
        have hmul : ((G.outEdges w).card : ℝ) * (k : ℝ)⁻¹ = ((G.inEdges w).card : ℝ) * (k : ℝ)⁻¹ := by
          linarith
        have hR : ((G.outEdges w).card : ℝ) = ((G.inEdges w).card : ℝ) :=
          mul_right_cancel₀ (inv_pos.mpr hk_pos).ne' hmul
        have hnat : (G.outEdges w).card = (G.inEdges w).card := by exact_mod_cast hR
        omega
      exact hno2 w hμw (by unfold GSNetwork.deg GSNetwork.inDeg GSNetwork.outDeg; omega)
    have hei_eq : ei = ((0 : Rn d), v i) :=
      Prod.ext hei_1 (by rw [hei_geom.2.1, hlam2_eq1, one_smul])
    exact ⟨hei_eq ▸ hei_G, hei_eq ▸ hei_flow⟩
  -- Cost saturation forces `G.flow.support = T.flow.support`, hence `G = T`!
  have hTsubG : T.flow.support ⊆ G.flow.support := by
    intro e he
    dsimp only [T] at he
    rw [starNetwork_support hd hm hp2 hu horth hinj] at he
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | ⟨i, rfl⟩
    · exact htrunk_mem
    · exact (hleaf_mem_and_fl i).1
  have hflow_on_T : ∀ e ∈ T.flow.support, G.flow e = T.flow e := by
    intro e he
    dsimp only [T] at he ⊢
    rw [starNetwork_support hd hm hp2 hu horth hinj] at he
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | ⟨i, rfl⟩
    · rw [htrunk_fl, starNetwork_flow_trunk hd hm hp2 hu horth hinj]
    · rw [(hleaf_mem_and_fl i).2, starNetwork_flow_leaf hd hm hp2 hu horth hinj i]
  have hdiff_empty : G.flow.support \ T.flow.support = ∅ := by
    have hsplit : G.cost p = (∑ e ∈ G.flow.support \ T.flow.support, dist e.1 e.2 * (G.flow e) ^ p) +
        T.cost p := by
      rw [cost_eq_sum, cost_eq_sum, ← Finset.sum_sdiff hTsubG]
      congr 1
      exact Finset.sum_congr rfl fun e he => by rw [hflow_on_T e he]
    have hsum0 : ∑ e ∈ G.flow.support \ T.flow.support, dist e.1 e.2 * (G.flow e) ^ p = 0 := by
      linarith
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have heG := (Finset.mem_sdiff.mp he).1
    have hpos : 0 < dist e.1 e.2 * (G.flow e) ^ p :=
      mul_pos (dist_pos.mpr (G.non_loop e heG)) (Real.rpow_pos_of_pos (G.flow_pos e heG) p)
    have hle := Finset.single_le_sum
      (f := fun x : Rn d × Rn d => dist x.1 x.2 * (G.flow x) ^ p)
      (fun x hx => mul_nonneg dist_nonneg (Real.rpow_nonneg (G.flow_pos x (Finset.mem_sdiff.mp hx).1).le p))
      he
    linarith
  have hsupp_eq : G.flow.support = T.flow.support :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty) hTsubG
  apply GSNetwork.ext_flow
  ext e
  by_cases he : e ∈ T.flow.support
  · exact hflow_on_T e he
  · rw [Finsupp.notMem_support_iff.mp (hsupp_eq ▸ he), Finsupp.notMem_support_iff.mp he]

/-- **Lemma 3(2) (Unique Global Optimality of Calibrated Stars):**
Under `(S)`, `starNetwork` is a global minimizer for `starBalance`; EVERY admissible network `G`
with `G.cost p ≤ T*.cost p` satisfies `G.cost p = T*.cost p` and `G.deg 0 = 2m + 1`; and if `G`
has no degree-2 internal vertices, then `G = T*` identically. -/
theorem calibration_star_unique_minimizer {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1)
    {u : Fin m → Rn d} (hu : ∀ j, ‖u j‖ = 1) (horth : ∀ j, ⟪u j, eLast d hd⟫_ℝ = 0)
    (hinj : Function.Injective (starVec hd p u))
    (hS : ∀ S : Finset (Fin (2 * m)), 2 ≤ S.card → S.card ≤ 2 * m - 1 →
      ‖∑ i ∈ S, starVec hd p u i‖ < (S.card : ℝ) ^ p) :
    let T := starNetwork hd hm hp2 hu horth hinj
    let μ := starBalance hd p u
    IsGlobalMinimizer T μ p ∧
      ∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ T.cost p →
        G.cost p = T.cost p ∧ G.deg 0 = 2 * m + 1 ∧
        ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = T) := by
  classical
  dsimp only
  set k : ℕ := 2 * m
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let S₀ : Rn d := -eLast d hd
  let v : Fin k → Rn d := starVec hd p u
  let T : GSNetwork d := starNetwork hd hm hp2 hu horth hinj
  let μ : Rn d →₀ ℝ := starBalance hd p u
  have hv_norm : ∀ i, ‖v i‖ = 1 := norm_starVec hd hm hp2 hu horth
  have hv_sum_vec : ∑ i : Fin k, v i = (k : ℝ) ^ p • eLast d hd := sum_starVec hd hm p u
  have hv_sum_norm : ‖∑ i : Fin k, v i‖ = (k : ℝ) ^ p := by
    rw [hv_sum_vec, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hk_pos p),
      norm_eLast d hd, mul_one]
  have hT_cost : T.cost p = 1 + (k : ℝ) ^ (1 - p) := starNetwork_cost hd hm hp2 hu horth hinj
  have hT_adm : T.Admissible μ := starNetwork_admissible hd hm hp2 hu horth hinj
  have hμ_form : μ = Finsupp.single S₀ (∑ _i : Fin k, ((k : ℝ)⁻¹)) -
      ∑ i : Fin k, Finsupp.single (v i) ((k : ℝ)⁻¹) := by
    have hsum1 : ∑ _i : Fin k, ((k : ℝ)⁻¹) = 1 := by
      simp [mul_inv_cancel₀ hk_pos.ne']
    rw [hsum1]; rfl
  have hSP : ∀ i : Fin k, S₀ ≠ v i := neg_eLast_ne_starVec hd hm p horth
  have hpoly := strict_calibration_polytope hk2 hp0 hp2 hv_norm hinj hv_sum_norm hS
  -- Calibration chain on any admissible DAG `H`
  have hdag_calib : ∀ H : GSNetwork d, H.Admissible μ → IsDAG H →
      T.cost p ≤ H.cost p ∧
      (H.cost p = T.cost p →
        ∃ f : Fin k → (Rn d × Rn d) → ℝ,
          (∀ i e, 0 ≤ f i e) ∧
          (∀ i e, f i e ≤ (k : ℝ)⁻¹) ∧
          (∀ i e, e ∉ H.flow.support → f i e = 0) ∧
          (∀ e ∈ H.flow.support, ∑ i : Fin k, f i e = H.flow e) ∧
          (∀ i x, (∑ e ∈ H.outEdges x, f i e) - (∑ e ∈ H.inEdges x, f i e) =
            (Finsupp.single S₀ ((k : ℝ)⁻¹) - Finsupp.single (v i) ((k : ℝ)⁻¹)) x) ∧
          (∀ e ∈ H.flow.support,
            ((∀ i, f i e = (k : ℝ)⁻¹) ∧ H.flow e = 1 ∧
              e.2 - e.1 = ‖e.2 - e.1‖ • eLast d hd) ∨
            (∃ i₀ : Fin k, f i₀ e = (k : ℝ)⁻¹ ∧ (∀ j, j ≠ i₀ → f j e = 0) ∧
              H.flow e = (k : ℝ)⁻¹ ∧ e.2 - e.1 = ‖e.2 - e.1‖ • v i₀))) := by
    intro H hHadm hHdag
    obtain ⟨f, hf_nn, hf_le, hf_supp, hf_sum, hf_div⟩ :=
      dag_commodity_decomp S₀ v hinj hSP H.flow.support.card H (fun _ => (k : ℝ)⁻¹)
        le_rfl hHdag (fun _ => inv_nonneg.mpr hk_pos.le) (hμ_form ▸ hHadm)
    let θ : (Rn d × Rn d) → Fin k → ℝ := fun e i => (k : ℝ) * f i e
    have hθ0 : ∀ e i, 0 ≤ θ e i := fun e i => mul_nonneg hk_pos.le (hf_nn i e)
    have hθ1 : ∀ e i, θ e i ≤ 1 := fun e i => by
      dsimp only [θ]
      calc (k : ℝ) * f i e ≤ (k : ℝ) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hf_le i e) hk_pos.le
        _ = 1 := mul_inv_cancel₀ hk_pos.ne'
    have hθ_sum : ∀ e ∈ H.flow.support, ∑ i : Fin k, θ e i = (k : ℝ) * H.flow e := fun e he => by
      dsimp only [θ]; rw [← Finset.mul_sum, hf_sum e he]
    -- Per-edge chain: `⟪∑ θ_i v_i, e.2 - e.1⟫ ≤ ‖∑ θ_i v_i‖ * ‖e.2 - e.1‖ ≤ (∑ θ_i)^p * ‖e.2 - e.1‖`
    have hstep1 : ∀ e ∈ H.flow.support,
        ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ ≤
          ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ := fun e _ => real_inner_le_norm _ _
    have hstep2 : ∀ e ∈ H.flow.support,
        ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ ≤
          (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ := fun e _ =>
      mul_le_mul_of_nonneg_right (hpoly (θ e) (hθ0 e) (hθ1 e)).1 (norm_nonneg _)
    -- Evaluate total inner product sum via `commodity_displacement`
    have hinner_sum : ∑ e ∈ H.flow.support, ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ =
        (k : ℝ) + (k : ℝ) ^ p := by
      have h1 : ∑ e ∈ H.flow.support, ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ =
          (k : ℝ) * ∑ i : Fin k, ∑ e ∈ H.flow.support, f i e * ⟪v i, e.2 - e.1⟫_ℝ := by
        have hrew : ∀ e ∈ H.flow.support,
            ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ =
            ∑ i : Fin k, (k : ℝ) * (f i e * ⟪v i, e.2 - e.1⟫_ℝ) := fun e _ => by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => by
            rw [real_inner_smul_left]; dsimp only [θ]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have h2 : ∀ i : Fin k, ∑ e ∈ H.flow.support, f i e * ⟪v i, e.2 - e.1⟫_ℝ =
          (k : ℝ)⁻¹ * ⟪v i, v i - S₀⟫_ℝ := fun i => commodity_displacement (hf_div i) (v i)
      simp_rw [h2, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      have h3 : ∀ i : Fin k, ⟪v i, v i - S₀⟫_ℝ = 1 + ⟪v i, eLast d hd⟫_ℝ := fun i => by
        dsimp only [S₀]; rw [sub_neg_eq_add, inner_add_right, real_inner_self_eq_norm_sq, hv_norm i, one_pow]
      simp_rw [h3, Finset.sum_add_distrib, ← sum_inner, hv_sum_vec, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one]
      simp
    -- Relate `(k : ℝ) ^ (-p) * ∑ (∑ θ_i)^p * ‖e.2 - e.1‖ = H.cost p`
    have hcost_scaled : (k : ℝ) ^ (-p) *
        ∑ e ∈ H.flow.support, (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ = H.cost p := by
      rw [cost_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hθ_sum e he, Real.mul_rpow hk_pos.le (H.flow_pos e he).le, dist_eq_norm_sub']
      have hkp : (k : ℝ) ^ (-p) * (k : ℝ) ^ p = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      calc (k : ℝ) ^ (-p) * ((k : ℝ) ^ p * (H.flow e) ^ p * ‖e.2 - e.1‖)
          = ((k : ℝ) ^ (-p) * (k : ℝ) ^ p) * (‖e.2 - e.1‖ * (H.flow e) ^ p) := by ring
        _ = ‖e.2 - e.1‖ * (H.flow e) ^ p := by rw [hkp, one_mul]
    have hT_scaled : (k : ℝ) ^ (-p) * ((k : ℝ) + (k : ℝ) ^ p) = T.cost p := by
      rw [hT_cost, mul_add]
      have h1 : (k : ℝ) ^ (-p) * (k : ℝ) = (k : ℝ) ^ (1 - p) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have h2 : (k : ℝ) ^ (-p) * (k : ℝ) ^ p = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      rw [h1, h2]; ring
    have hsum_le1 : ∑ e ∈ H.flow.support, ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ ≤
        ∑ e ∈ H.flow.support, ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ :=
      Finset.sum_le_sum hstep1
    have hsum_le2 : ∑ e ∈ H.flow.support, ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ ≤
        ∑ e ∈ H.flow.support, (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ :=
      Finset.sum_le_sum hstep2
    have hkp_pos : 0 < (k : ℝ) ^ (-p) := Real.rpow_pos_of_pos hk_pos (-p)
    have hge : T.cost p ≤ H.cost p := by
      rw [← hT_scaled, ← hcost_scaled, ← hinner_sum]
      exact mul_le_mul_of_nonneg_left (hsum_le1.trans hsum_le2) hkp_pos.le
    refine ⟨hge, fun hEq => ?_⟩
    -- Equality forces edgewise equality in BOTH steps!
    have htot_eq : ∑ e ∈ H.flow.support, ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ =
        ∑ e ∈ H.flow.support, (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ := by
      have : (k : ℝ) ^ (-p) * ∑ e ∈ H.flow.support, ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ =
          (k : ℝ) ^ (-p) * ∑ e ∈ H.flow.support, (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ := by
        rw [hinner_sum, hT_scaled, hcost_scaled, hEq]
      exact mul_left_cancel₀ hkp_pos.ne' this
    have heq1 : ∀ e ∈ H.flow.support,
        ⟪∑ i : Fin k, θ e i • v i, e.2 - e.1⟫_ℝ = ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ :=
      (Finset.sum_eq_sum_iff_of_le hstep1).mp (le_antisymm hsum_le1 (htot_eq ▸ hsum_le2))
    have heq2 : ∀ e ∈ H.flow.support,
        ‖∑ i : Fin k, θ e i • v i‖ * ‖e.2 - e.1‖ = (∑ i : Fin k, θ e i) ^ p * ‖e.2 - e.1‖ :=
      (Finset.sum_eq_sum_iff_of_le hstep2).mp (le_antisymm hsum_le2 (htot_eq ▸ hsum_le1))
    refine ⟨f, hf_nn, hf_le, hf_supp, hf_sum, hf_div, fun e he => ?_⟩
    have hlen_pos : 0 < ‖e.2 - e.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (H.non_loop e he).symm)
    have hnorm_eq : ‖∑ i : Fin k, θ e i • v i‖ = (∑ i : Fin k, θ e i) ^ p :=
      mul_right_cancel₀ hlen_pos.ne' (heq2 e he)
    have hθ_ne0 : θ e ≠ 0 := by
      intro h0
      have hpos : 0 < ∑ i : Fin k, θ e i := by
        rw [hθ_sum e he]; exact mul_pos hk_pos (H.flow_pos e he)
      rw [h0] at hpos; simp at hpos
    rcases (hpoly (θ e) (hθ0 e) (hθ1 e)).2 hnorm_eq with h0 | h1 | ⟨i₀, hi₀⟩
    · exact absurd h0 hθ_ne0
    · left
      have hfi : ∀ i : Fin k, f i e = (k : ℝ)⁻¹ := fun i => by
        have hti : θ e i = 1 := congrFun h1 i
        dsimp only [θ] at hti
        exact (eq_inv_of_mul_eq_one_right hti)
      have hflow1 : H.flow e = 1 := by
        rw [← hf_sum e he]; simp [hfi, mul_inv_cancel₀ hk_pos.ne']
      have hcs := heq1 e he
      have hsum_v : ∑ i : Fin k, θ e i • v i = (k : ℝ) ^ p • eLast d hd := by
        rw [h1]; simp only [one_smul]; exact hv_sum_vec
      rw [hsum_v, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hk_pos p), norm_eLast d hd, mul_one] at hcs
      have hinner_e : ⟪eLast d hd, e.2 - e.1⟫_ℝ = ‖e.2 - e.1‖ :=
        mul_left_cancel₀ (Real.rpow_pos_of_pos hk_pos p).ne' (by simpa [mul_one] using hcs)
      exact ⟨hfi, hflow1, eq_norm_smul_of_inner_eq_norm (norm_eLast d hd) hinner_e⟩
    · right
      have hfi₀ : f i₀ e = (k : ℝ)⁻¹ := by
        have hti : θ e i₀ = 1 := by rw [hi₀, Pi.single_eq_same]
        exact eq_inv_of_mul_eq_one_right hti
      have hfj0 : ∀ j, j ≠ i₀ → f j e = 0 := fun j hji => by
        have htj : θ e j = 0 := by rw [hi₀, Pi.single_eq_of_ne hji]
        dsimp only [θ] at htj
        exact (mul_eq_zero.mp htj).resolve_left hk_pos.ne'
      have hflowk : H.flow e = (k : ℝ)⁻¹ := by
        rw [← hf_sum e he, Finset.sum_eq_single i₀]
        · exact hfi₀
        · intro j _ hji; exact hfj0 j hji
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hcs := heq1 e he
      have hsum_v : ∑ i : Fin k, θ e i • v i = v i₀ := by
        rw [hi₀, Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum_v, hv_norm i₀, one_mul] at hcs
      exact ⟨i₀, hfi₀, hfj0, hflowk, eq_norm_smul_of_inner_eq_norm (hv_norm i₀) hcs⟩
  -- Global minimality of `T`
  have hglobal : IsGlobalMinimizer T μ p := by
    refine ⟨hT_adm, fun G hGadm => ?_⟩
    obtain ⟨G', hG'adm, hG'dag, hG'le, _⟩ := exists_dag_le_cost hp0 G.flow.support.card G le_rfl hGadm
    exact (hdag_calib G' hG'adm hG'dag).1.trans hG'le
  refine ⟨hglobal, fun G hGadm hGle => ?_⟩
  have hGeq : G.cost p = T.cost p := le_antisymm hGle (hglobal.2 G hGadm)
  -- `G` MUST be a DAG (else cycle cancellation gives `< T.cost p`, contradiction!)
  have hGdag : IsDAG G := by
    by_contra hnot
    obtain ⟨G', hG'adm, hG'dag, _, hG'lt⟩ := exists_dag_le_cost hp0 G.flow.support.card G le_rfl hGadm
    have h1 := (hdag_calib G' hG'adm hG'dag).1
    have h2 := hG'lt hnot
    linarith
  obtain ⟨f, hf_nn, _, hf_supp, hf_sum, hf_div, hedge_class⟩ := (hdag_calib G hGadm hGdag).2 hGeq
  -- Geometric localization via the two graph-cut invariants
  set ck : ℝ := (k : ℝ) ^ (p - 1)
  have hck0 : 0 < ck := ck_pos hm p
  have hck1 : ck < 1 := ck_lt_one hm hp2
  have h1m_pos : 0 < 1 - ck ^ 2 := by nlinarith
  set sk : ℝ := Real.sqrt (1 - ck ^ 2)
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr h1m_pos
  have hsk_sq : sk ^ 2 = 1 - ck ^ 2 := Real.sq_sqrt h1m_pos.le
  have hv_def : ∀ i : Fin k, v i = ck • eLast d hd + sk • uFull u i := fun _ => rfl
  -- Helper: any `f i`-active edge is either trunk or leaf-`i`
  have hact_class : ∀ i (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      ((∀ j, f j e = (k : ℝ)⁻¹) ∧ G.flow e = 1 ∧ e.2 - e.1 = ‖e.2 - e.1‖ • eLast d hd) ∨
      (f i e = (k : ℝ)⁻¹ ∧ (∀ j, j ≠ i → f j e = 0) ∧ G.flow e = (k : ℝ)⁻¹ ∧
        e.2 - e.1 = ‖e.2 - e.1‖ • v i) := by
    intro i e he hfe
    rcases hedge_class e he with htr | ⟨i₀, hi₀, hfj, hfl, hdir⟩
    · exact Or.inl htr
    · have hii₀ : i = i₀ := by
        by_contra hne; linarith [hfj i hne]
      subst hii₀; exact Or.inr ⟨hi₀, hfj, hfl, hdir⟩
  -- Define normal vector `wVec i = sk • eLast - ck • uFull i` (orthogonal to `v i`, orthonormal with `v i`)
  let wVec : Fin k → Rn d := fun i => sk • eLast d hd - ck • uFull u i
  have hw_orth_v : ∀ i, ⟪v i, wVec i⟫_ℝ = 0 := fun i => by
    rw [hv_def i]
    dsimp only [wVec]
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow,
      real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow,
      inner_uFull_eLast hd horth i, inner_eLast_uFull hd horth i]
    ring
  have hw_norm : ∀ i, ‖wVec i‖ = 1 := fun i => by
    have hsq : ‖wVec i‖ ^ 2 = 1 := by
      dsimp only [wVec]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hsk_pos, abs_of_pos hck0, norm_eLast d hd, norm_uFull hu i, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_eLast_uFull hd horth i, hsk_sq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  -- (1) Every `f i`-active edge lies in `span {eLast, uFull i}`
  have hperp_zero : ∀ (i : Fin k) (z : Rn d), ⟪eLast d hd, z⟫_ℝ = 0 → ⟪uFull u i, z⟫_ℝ = 0 →
      ∀ e ∈ G.flow.support, 0 < f i e → ⟪e.1, z⟫_ℝ = 0 ∧ ⟪e.2, z⟫_ℝ = 0 := by
    intro i z hz1 hz2
    have hzv : ⟪v i, z⟫_ℝ = 0 := by
      rw [hv_def i, inner_add_left, real_inner_smul_left, real_inner_smul_left, hz1, hz2]; ring
    have hstep_eq : ∀ e ∈ G.flow.support, 0 < f i e → ⟪e.2, z⟫_ℝ = ⟪e.1, z⟫_ℝ := by
      intro e he hfe
      have hdiff : ⟪e.2 - e.1, z⟫_ℝ = 0 := by
        rcases hact_class i e he hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
        · rw [hdir, real_inner_smul_left, hz1, mul_zero]
        · rw [hdir, real_inner_smul_left, hzv, mul_zero]
      rw [inner_sub_left] at hdiff; linarith
    have hS0 : ⟪S₀, z⟫_ℝ = 0 := by dsimp only [S₀]; rw [inner_neg_left, hz1, neg_zero]
    have hup := commodity_cut_upper hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_supp i) (hf_div i)
      z 0 hS0.le (fun e he hfe => (hstep_eq e he hfe).le)
    have hdn := commodity_cut_upper hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_supp i) (hf_div i)
      (-z) 0 (by rw [inner_neg_right, hS0, neg_zero])
      (fun e he hfe => by rw [inner_neg_right, inner_neg_right, hstep_eq e he hfe])
    intro e he hfe
    have h1 := hup e he hfe
    have h2 := hdn e he hfe
    rw [inner_neg_right, inner_neg_right] at h2
    exact ⟨by linarith, by linarith⟩
  -- (2) Every `f i`-active edge satisfies `⟪·, uFull u i⟫ ≥ 0` and `⟪·, eLast⟫ ≥ -1`
  have hu_nonneg : ∀ (i : Fin k) (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      0 ≤ ⟪e.1, uFull u i⟫_ℝ ∧ 0 ≤ ⟪e.2, uFull u i⟫_ℝ := by
    intro i
    have hS0 : ⟪S₀, -uFull u i⟫_ℝ ≤ 0 := by
      dsimp only [S₀]; rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm,
        inner_uFull_eLast hd horth i]
    have hst : ∀ e ∈ G.flow.support, 0 < f i e → ⟪e.2, -uFull u i⟫_ℝ ≤ ⟪e.1, -uFull u i⟫_ℝ := by
      intro e he hfe
      have hdiff : 0 ≤ ⟪e.2 - e.1, uFull u i⟫_ℝ := by
        rcases hact_class i e he hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
        · rw [hdir, real_inner_smul_left, real_inner_comm, inner_uFull_eLast hd horth i, mul_zero]
        · rw [hdir, real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, inner_eLast_uFull hd horth i,
            real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
          exact mul_nonneg (norm_nonneg _) hsk_pos.le
      rw [inner_sub_left] at hdiff
      rw [inner_neg_right, inner_neg_right]; linarith
    intro e he hfe
    have h := commodity_cut_upper hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_supp i) (hf_div i)
      (-uFull u i) 0 hS0 hst e he hfe
    rw [inner_neg_right, inner_neg_right] at h
    exact ⟨by linarith, by linarith⟩
  have heLast_ge_neg1 : ∀ (i : Fin k) (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      -1 ≤ ⟪e.1, eLast d hd⟫_ℝ ∧ -1 ≤ ⟪e.2, eLast d hd⟫_ℝ := by
    intro i
    have hS0 : ⟪S₀, -eLast d hd⟫_ℝ ≤ 1 := by
      dsimp only [S₀]; rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
        norm_eLast d hd, one_pow]
    have hst : ∀ e ∈ G.flow.support, 0 < f i e → ⟪e.2, -eLast d hd⟫_ℝ ≤ ⟪e.1, -eLast d hd⟫_ℝ := by
      intro e he hfe
      have hdiff : 0 ≤ ⟪e.2 - e.1, eLast d hd⟫_ℝ := by
        rcases hact_class i e he hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
        · rw [hdir, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one]
          exact norm_nonneg _
        · rw [hdir, real_inner_smul_left, inner_starVec_eLast hd p horth i]
          exact mul_nonneg (norm_nonneg _) hck0.le
      rw [inner_sub_left] at hdiff; rw [inner_neg_right, inner_neg_right]; linarith
    intro e he hfe
    have h := commodity_cut_upper hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_supp i) (hf_div i)
      (-eLast d hd) 1 hS0 hst e he hfe
    rw [inner_neg_right, inner_neg_right] at h
    exact ⟨by linarith, by linarith⟩
  -- (3) Every `f i`-active edge satisfies `⟪·, wVec i⟫ ≤ 0` and `⟪·, v i⟫ ≤ 1`
  have hw_nonpos : ∀ (i : Fin k) (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      ⟪e.1, wVec i⟫_ℝ ≤ 0 ∧ ⟪e.2, wVec i⟫_ℝ ≤ 0 := by
    intro i
    have hP0 : ¬ (0 < ⟪v i, wVec i⟫_ℝ) := by rw [hw_orth_v i]; exact lt_irrefl 0
    have hcl : ∀ e ∈ G.flow.support, 0 < f i e → 0 < ⟪e.1, wVec i⟫_ℝ → 0 < ⟪e.2, wVec i⟫_ℝ := by
      intro e he hfe h1
      have hdiff : 0 ≤ ⟪e.2 - e.1, wVec i⟫_ℝ := by
        rcases hact_class i e he hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
        · rw [hdir, real_inner_smul_left]
          have hew : ⟪eLast d hd, wVec i⟫_ℝ = sk := by
            dsimp only [wVec]
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one,
              real_inner_comm, inner_uFull_eLast hd horth i, mul_zero, sub_zero]
          rw [hew]; exact mul_nonneg (norm_nonneg _) hsk_pos.le
        · rw [hdir, real_inner_smul_left, hw_orth_v i, mul_zero]
      rw [inner_sub_left] at hdiff; linarith
    intro e he hfe
    have h := commodity_cut_forward_closed_empty hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_div i)
      (fun x => 0 < ⟪x, wVec i⟫_ℝ) hP0 hcl e he hfe
    exact ⟨not_lt.mp h.1, not_lt.mp h.2⟩
  have hv_le_one : ∀ (i : Fin k) (e : Rn d × Rn d), e ∈ G.flow.support → 0 < f i e →
      ⟪e.1, v i⟫_ℝ ≤ 1 ∧ ⟪e.2, v i⟫_ℝ ≤ 1 := by
    intro i
    have hP0 : ¬ (1 < ⟪v i, v i⟫_ℝ) := by rw [real_inner_self_eq_norm_sq, hv_norm i, one_pow]; norm_num
    have hcl : ∀ e ∈ G.flow.support, 0 < f i e → 1 < ⟪e.1, v i⟫_ℝ → 1 < ⟪e.2, v i⟫_ℝ := by
      intro e he hfe h1
      have hdiff : 0 ≤ ⟪e.2 - e.1, v i⟫_ℝ := by
        rcases hact_class i e he hfe with ⟨_, _, hdir⟩ | ⟨_, _, _, hdir⟩
        · rw [hdir, real_inner_smul_left, real_inner_comm, inner_starVec_eLast hd p horth i]
          exact mul_nonneg (norm_nonneg _) hck0.le
        · rw [hdir, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm i, one_pow, mul_one]
          exact norm_nonneg _
      rw [inner_sub_left] at hdiff; linarith
    intro e he hfe
    have h := commodity_cut_forward_closed_empty hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_div i)
      (fun x => 1 < ⟪x, v i⟫_ℝ) hP0 hcl e he hfe
    exact ⟨not_lt.mp h.1, not_lt.mp h.2⟩
  -- (4) Exact geometry of TRUNK edges: `e.1 = t₁ • eLast`, `e.2 = t₂ • eLast` with `-1 ≤ t₁ < t₂ ≤ 0`
  have htrunk_geom : ∀ e ∈ G.flow.support, (∀ i, f i e = (k : ℝ)⁻¹) →
      e.1 = ⟪e.1, eLast d hd⟫_ℝ • eLast d hd ∧ e.2 = ⟪e.2, eLast d hd⟫_ℝ • eLast d hd ∧
      -1 ≤ ⟪e.1, eLast d hd⟫_ℝ ∧ ⟪e.1, eLast d hd⟫_ℝ < ⟪e.2, eLast d hd⟫_ℝ ∧
      ⟪e.2, eLast d hd⟫_ℝ ≤ 0 := by
    intro e he hall
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨m, by omega⟩
    have hu_opp : uFull u i₁ = -uFull u i₀ := by
      unfold uFull
      have h0 : i₀.1 < m := by simp [i₀]; omega
      have h1 : ¬ (i₁.1 < m) := by simp [i₁]
      simp only [h0, h1, dite_true, dite_false]
      congr 1; ext; simp [i₀, i₁]
    have hfi0 : 0 < f i₀ e := by rw [hall i₀]; positivity
    have hfi1 : 0 < f i₁ e := by rw [hall i₁]; positivity
    have hu0 := hu_nonneg i₀ e he hfi0
    have hu1 := hu_nonneg i₁ e he hfi1
    rw [hu_opp, inner_neg_right, inner_neg_right] at hu1
    have hu_eq1 : ⟪e.1, uFull u i₀⟫_ℝ = 0 := by linarith
    have hu_eq2 : ⟪e.2, uFull u i₀⟫_ℝ = 0 := by linarith
    have hon_line : ∀ x : Rn d, (∀ z, ⟪eLast d hd, z⟫_ℝ = 0 → ⟪uFull u i₀, z⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0) →
        ⟪x, uFull u i₀⟫_ℝ = 0 → x = ⟪x, eLast d hd⟫_ℝ • eLast d hd := by
      intro x hperp hxu
      let r : Rn d := x - ⟪x, eLast d hd⟫_ℝ • eLast d hd
      have hr1 : ⟪eLast d hd, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eLast d hd, one_pow, mul_one, real_inner_comm, sub_self]
      have hr2 : ⟪uFull u i₀, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_right, real_inner_smul_right, inner_uFull_eLast hd horth i₀,
          mul_zero, sub_zero, real_inner_comm, hxu]
      have hxr : ⟪x, r⟫_ℝ = 0 := hperp r hr1 hr2
      have hrr : ⟪r, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_left, real_inner_smul_left, hxr, hr1, mul_zero, sub_self]
      rw [real_inner_self_eq_norm_sq] at hrr
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hrr))
    have he1_line : e.1 = ⟪e.1, eLast d hd⟫_ℝ • eLast d hd :=
      hon_line e.1 (fun z h1 h2 => (hperp_zero i₀ z h1 h2 e he hfi0).1) hu_eq1
    have he2_line : e.2 = ⟪e.2, eLast d hd⟫_ℝ • eLast d hd :=
      hon_line e.2 (fun z h1 h2 => (hperp_zero i₀ z h1 h2 e he hfi0).2) hu_eq2
    have hge1 := (heLast_ge_neg1 i₀ e he hfi0).1
    have hdir : e.2 - e.1 = ‖e.2 - e.1‖ • eLast d hd := by
      rcases hact_class i₀ e he hfi0 with ⟨_, _, hd'⟩ | ⟨_, hfj, _, _⟩
      · exact hd'
      · have hne : i₁ ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
        linarith [hfj i₁ hne]
    have hlt : ⟪e.1, eLast d hd⟫_ℝ < ⟪e.2, eLast d hd⟫_ℝ := by
      have hpos : 0 < ‖e.2 - e.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (G.non_loop e he).symm)
      have hdiff : ⟪e.2 - e.1, eLast d hd⟫_ℝ = ‖e.2 - e.1‖ := by
        conv_lhs => rw [hdir]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one]
      rw [inner_sub_left] at hdiff; linarith
    have hle0 : ⟪e.2, eLast d hd⟫_ℝ ≤ 0 := by
      have hw := (hw_nonpos i₀ e he hfi0).2
      rw [he2_line, real_inner_smul_left] at hw
      have hew : ⟪eLast d hd, wVec i₀⟫_ℝ = sk := by
        dsimp only [wVec]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eLast d hd, one_pow, mul_one,
          real_inner_comm, inner_uFull_eLast hd horth i₀, mul_zero, sub_zero]
      rw [hew] at hw
      exact nonpos_of_mul_nonpos_left hw hsk_pos
    exact ⟨he1_line, he2_line, hge1, hlt, hle0⟩
  -- (5) Exact geometry of LEAF-`i` edges: `e.1 = λ₁ • v i`, `e.2 = λ₂ • v i` with `0 ≤ λ₁ < λ₂ ≤ 1`
  have hleaf_geom : ∀ (i : Fin k) (e : Rn d × Rn d), e ∈ G.flow.support →
      f i e = (k : ℝ)⁻¹ → (∀ j, j ≠ i → f j e = 0) →
      e.1 = ⟪e.1, v i⟫_ℝ • v i ∧ e.2 = ⟪e.2, v i⟫_ℝ • v i ∧
      0 ≤ ⟪e.1, v i⟫_ℝ ∧ ⟪e.1, v i⟫_ℝ < ⟪e.2, v i⟫_ℝ ∧ ⟪e.2, v i⟫_ℝ ≤ 1 := by
    intro i
    -- First rule out `W₂(x) := 0 < ⟪x, uFull u i⟫ ∧ ⟪x, wVec i⟫ < 0` on all `f i`-active edges!
    have hnoW2 : ∀ e ∈ G.flow.support, 0 < f i e →
        ¬ (0 < ⟪e.1, uFull u i⟫_ℝ ∧ ⟪e.1, wVec i⟫_ℝ < 0) ∧
        ¬ (0 < ⟪e.2, uFull u i⟫_ℝ ∧ ⟪e.2, wVec i⟫_ℝ < 0) := by
      refine commodity_cut_forward_closed_empty hGdag (inv_nonneg.mpr hk_pos.le) (hf_nn i) (hf_div i)
        (fun x => 0 < ⟪x, uFull u i⟫_ℝ ∧ ⟪x, wVec i⟫_ℝ < 0)
        (fun h => by rw [hw_orth_v i] at h; exact lt_irrefl 0 h.2) ?_
      intro e he hfe ⟨hu1, hw1⟩
      rcases hact_class i e he hfe with ⟨hall, _, _⟩ | ⟨_, _, _, hdir⟩
      · have htr := htrunk_geom e he hall
        rw [htr.1, real_inner_smul_left, inner_eLast_uFull hd horth i, mul_zero] at hu1
        exact absurd hu1 (lt_irrefl 0)
      · have hu2 : ⟪e.2, uFull u i⟫_ℝ = ⟪e.1, uFull u i⟫_ℝ + ‖e.2 - e.1‖ * sk := by
          have hsub : ⟪e.2 - e.1, uFull u i⟫_ℝ = ‖e.2 - e.1‖ * sk := by
            conv_lhs => rw [hdir]
            rw [real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, inner_eLast_uFull hd horth i,
              real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
          rw [inner_sub_left] at hsub; linarith
        have hw2 : ⟪e.2, wVec i⟫_ℝ = ⟪e.1, wVec i⟫_ℝ := by
          have hsub : ⟪e.2 - e.1, wVec i⟫_ℝ = 0 := by
            rw [hdir, real_inner_smul_left, hw_orth_v i, mul_zero]
          rw [inner_sub_left] at hsub; linarith
        exact ⟨by nlinarith [norm_nonneg (e.2 - e.1)], hw2 ▸ hw1⟩
    intro e he hfi hfj
    have hfe : 0 < f i e := by rw [hfi]; positivity
    have hdir : e.2 - e.1 = ‖e.2 - e.1‖ • v i := by
      rcases hedge_class e he with ⟨hall, _, _⟩ | ⟨i₀, _, hfj₀, _, hdir⟩
      · exfalso
        -- `k ≥ 2` gives some `j ≠ i`, where `f j e = 0` contradicts `f j e = k⁻¹`
        have hexj : ∃ j : Fin k, j ≠ i := by
          by_cases h0 : i.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        obtain ⟨j, hji⟩ := hexj
        have := hall j; rw [hfj j hji] at this; exact (inv_pos.mpr hk_pos).ne this
      · have hii₀ : i = i₀ := by by_contra hne; linarith [hfj₀ i hne]
        subst hii₀; exact hdir
    have hlen_pos : 0 < ‖e.2 - e.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (G.non_loop e he).symm)
    have hu1_nn := (hu_nonneg i e he hfe).1
    have hu2_pos : 0 < ⟪e.2, uFull u i⟫_ℝ := by
      have hsub : ⟪e.2 - e.1, uFull u i⟫_ℝ = ‖e.2 - e.1‖ * sk := by
        conv_lhs => rw [hdir]
        rw [real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_eLast_uFull hd horth i,
          real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
      rw [inner_sub_left] at hsub
      nlinarith
    have hw2_np := (hw_nonpos i e he hfe).2
    have hw2_zero : ⟪e.2, wVec i⟫_ℝ = 0 := by
      by_contra hne
      have hlt : ⟪e.2, wVec i⟫_ℝ < 0 := lt_of_le_of_ne hw2_np hne
      exact (hnoW2 e he hfe).2 ⟨hu2_pos, hlt⟩
    have hw1_zero : ⟪e.1, wVec i⟫_ℝ = 0 := by
      have hsub : ⟪e.2 - e.1, wVec i⟫_ℝ = 0 := by
        rw [hdir, real_inner_smul_left, hw_orth_v i, mul_zero]
      rw [inner_sub_left] at hsub; linarith
    -- Any `x` orthogonal to `wVec i` and `{eLast, uFull i}^⊥` equals `⟪x, v i⟫ • v i`!
    have hon_ray : ∀ x : Rn d, (∀ z, ⟪eLast d hd, z⟫_ℝ = 0 → ⟪uFull u i, z⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0) →
        ⟪x, wVec i⟫_ℝ = 0 → x = ⟪x, v i⟫_ℝ • v i := by
      intro x hperp hxw
      let r : Rn d := x - ⟪x, v i⟫_ℝ • v i
      have hrv : ⟪v i, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hv_norm i, one_pow, mul_one, real_inner_comm, sub_self]
      have hrw : ⟪wVec i, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_right, real_inner_smul_right, real_inner_comm (v i) (wVec i),
          hw_orth_v i, mul_zero, sub_zero, real_inner_comm, hxw]
      -- `eLast = ck • v i + sk • wVec i` and `uFull u i = sk • v i - ck • wVec i`
      have heL_comb : eLast d hd = ck • v i + sk • wVec i := by
        rw [hv_def i]; dsimp only [wVec]
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        have hsum_sq : ck * ck + sk * sk = 1 := by nlinarith [hsk_sq]
        have hcomm : ck * sk = sk * ck := mul_comm _ _
        calc eLast d hd = (ck * ck + sk * sk) • eLast d hd := by rw [hsum_sq, one_smul]
          _ = (ck * ck) • eLast d hd + (ck * sk) • uFull u i +
              ((sk * sk) • eLast d hd - (sk * ck) • uFull u i) := by
              rw [add_smul, hcomm]; abel
      have hu_comb : uFull u i = sk • v i - ck • wVec i := by
        rw [hv_def i]; dsimp only [wVec]
        rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        have hsum_sq : sk * sk + ck * ck = 1 := by nlinarith [hsk_sq]
        have hcomm : sk * ck = ck * sk := mul_comm _ _
        calc uFull u i = (sk * sk + ck * ck) • uFull u i := by rw [hsum_sq, one_smul]
          _ = (sk * ck) • eLast d hd + (sk * sk) • uFull u i -
              ((ck * sk) • eLast d hd - (ck * ck) • uFull u i) := by
              rw [add_smul, hcomm]; abel
      have hr1 : ⟪eLast d hd, r⟫_ℝ = 0 := by
        rw [heL_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hrv, hrw]; ring
      have hr2 : ⟪uFull u i, r⟫_ℝ = 0 := by
        rw [hu_comb, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hrv, hrw]; ring
      have hxr : ⟪x, r⟫_ℝ = 0 := hperp r hr1 hr2
      have hrr : ⟪r, r⟫_ℝ = 0 := by
        dsimp only [r]; rw [inner_sub_left, real_inner_smul_left, hxr, hrv, mul_zero, sub_self]
      rw [real_inner_self_eq_norm_sq] at hrr
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hrr))
    have he1_ray : e.1 = ⟪e.1, v i⟫_ℝ • v i :=
      hon_ray e.1 (fun z h1 h2 => (hperp_zero i z h1 h2 e he hfe).1) hw1_zero
    have he2_ray : e.2 = ⟪e.2, v i⟫_ℝ • v i :=
      hon_ray e.2 (fun z h1 h2 => (hperp_zero i z h1 h2 e he hfe).2) hw2_zero
    have hlam1_nn : 0 ≤ ⟪e.1, v i⟫_ℝ := by
      rw [he1_ray, real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_eLast_uFull hd horth i,
        real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one] at hu1_nn
      exact nonneg_of_mul_nonneg_left hu1_nn hsk_pos
    have hlam_lt : ⟪e.1, v i⟫_ℝ < ⟪e.2, v i⟫_ℝ := by
      have hsub : ⟪e.2 - e.1, v i⟫_ℝ = ‖e.2 - e.1‖ := by
        conv_lhs => rw [hdir]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm i, one_pow, mul_one]
      rw [inner_sub_left] at hsub; linarith
    have hlam2_le1 : ⟪e.2, v i⟫_ℝ ≤ 1 := (hv_le_one i e he hfe).2
    exact ⟨he1_ray, he2_ray, hlam1_nn, hlam_lt, hlam2_le1⟩
  -- (6) Cut `{x | ⟪x, uFull u i⟫ = 0}` gives a UNIQUE leaf-`i` edge leaving `0` for every `i : Fin k`!
  have hex_unique_leaf0 : ∀ i : Fin k,
      ∃! e : Rn d × Rn d, e ∈ G.outEdges 0 ∧ f i e = (k : ℝ)⁻¹ ∧ (∀ j, j ≠ i → f j e = 0) := by
    intro i
    let Q : Rn d → Prop := fun x => ⟪x, uFull u i⟫_ℝ = 0
    have hcut := commodity_cut_sum (hf_div i) Q
    have hQS0 : Q S₀ := by
      dsimp only [Q, S₀]; rw [inner_neg_left, inner_eLast_uFull hd horth i, neg_zero]
    have hQP0 : ¬ Q (v i) := by
      dsimp only [Q]; rw [hv_def i, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_eLast_uFull hd horth i, real_inner_self_eq_norm_sq,
        norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
      exact hsk_pos.ne'
    rw [if_pos hQS0, if_neg hQP0, sub_zero] at hcut
    -- Backward sum is `0` because every `f i`-active edge has `0 ≤ ⟪e.1, uFull i⟫ ≤ ⟪e.2, uFull i⟫`
    have hback0 : ∑ e ∈ G.flow.support.filter (fun e => ¬ Q e.1 ∧ Q e.2), f i e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨heG, hne1, hq2⟩ := Finset.mem_filter.mp he
      by_contra hnz
      have hfe : 0 < f i e := lt_of_le_of_ne (hf_nn i e) (Ne.symm hnz)
      have hu1 := (hu_nonneg i e heG hfe).1
      rcases hact_class i e heG hfe with ⟨hall, _, _⟩ | ⟨hfi, hfj, _, _⟩
      · have htr := htrunk_geom e heG hall
        apply hne1; dsimp only [Q]
        rw [htr.1, real_inner_smul_left, inner_eLast_uFull hd horth i, mul_zero]
      · have hlf := hleaf_geom i e heG hfi hfj
        have hu2 : ⟪e.2, uFull u i⟫_ℝ = ⟪e.2, v i⟫_ℝ * sk := by
          conv_lhs => rw [hlf.2.1]
          rw [real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, inner_eLast_uFull hd horth i,
            real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
        have hpos : 0 < ⟪e.2, v i⟫_ℝ * sk := mul_pos (by linarith [hlf.2.2.1, hlf.2.2.2.1]) hsk_pos
        dsimp only [Q] at hq2; linarith
    rw [hback0, sub_zero] at hcut
    -- Forward sum over `F_i := {e ∈ G.outEdges 0 | leaf-i}`: every crossing edge with `f i e > 0` is in `F_i`!
    let Fi : Finset (Rn d × Rn d) :=
      (G.outEdges 0).filter fun e => f i e = (k : ℝ)⁻¹ ∧ (∀ j, j ≠ i → f j e = 0)
    have hfwd_eq : ∑ e ∈ G.flow.support.filter (fun e => Q e.1 ∧ ¬ Q e.2), f i e =
        ∑ _e ∈ Fi, ((k : ℝ)⁻¹) := by
      have hsub : Fi ⊆ G.flow.support.filter (fun e => Q e.1 ∧ ¬ Q e.2) := by
        intro e he
        obtain ⟨heOut, hfi, hfj⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, he1⟩ := mem_outEdges_iff.mp heOut
        have hlf := hleaf_geom i e heG hfi hfj
        refine Finset.mem_filter.mpr ⟨heG, ?_, ?_⟩
        · dsimp only [Q]; rw [he1, inner_zero_left]
        · dsimp only [Q]
          have hu2 : ⟪e.2, uFull u i⟫_ℝ = ⟪e.2, v i⟫_ℝ * sk := by
            conv_lhs => rw [hlf.2.1]
            rw [real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, inner_eLast_uFull hd horth i,
              real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
          rw [hu2]; exact (mul_pos (by linarith [hlf.2.2.1, hlf.2.2.2.1]) hsk_pos).ne'
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2.1
      · intro e he hnot
        obtain ⟨heG, hq1, hnq2⟩ := Finset.mem_filter.mp he
        by_contra hnz
        have hfe : 0 < f i e := lt_of_le_of_ne (hf_nn i e) (Ne.symm hnz)
        rcases hact_class i e heG hfe with ⟨hall, _, _⟩ | ⟨hfi, hfj, _, _⟩
        · have htr := htrunk_geom e heG hall
          apply hnq2; dsimp only [Q]
          rw [htr.2.1, real_inner_smul_left, inner_eLast_uFull hd horth i, mul_zero]
        · have hlf := hleaf_geom i e heG hfi hfj
          have hu1 : ⟪e.1, uFull u i⟫_ℝ = ⟪e.1, v i⟫_ℝ * sk := by
            conv_lhs => rw [hlf.1]
            rw [real_inner_smul_left, hv_def i, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, inner_eLast_uFull hd horth i,
              real_inner_self_eq_norm_sq, norm_uFull hu i, one_pow, mul_zero, zero_add, mul_one]
          dsimp only [Q] at hq1
          have hlam1_0 : ⟪e.1, v i⟫_ℝ = 0 := (mul_eq_zero.mp (hu1.symm.trans hq1)).resolve_right hsk_pos.ne'
          have he1_0 : e.1 = 0 := by rw [hlf.1, hlam1_0, zero_smul]
          exact hnot (Finset.mem_filter.mpr ⟨mem_outEdges_iff.mpr ⟨heG, he1_0⟩, hfi, hfj⟩)
    rw [hfwd_eq, Finset.sum_const, nsmul_eq_mul] at hcut
    have hcard1 : Fi.card = 1 := by
      have : (Fi.card : ℝ) = 1 := mul_right_cancel₀ (inv_pos.mpr hk_pos).ne' (by linarith)
      exact_mod_cast this
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨e₀, ?_, fun e he => ?_⟩
    · have hmem : e₀ ∈ Fi := he₀ ▸ Finset.mem_singleton_self e₀
      have := Finset.mem_filter.mp hmem
      exact ⟨this.1, this.2.1, this.2.2⟩
    · have hmem : e ∈ Fi := Finset.mem_filter.mpr ⟨he.1, he.2.1, he.2.2⟩
      rw [he₀] at hmem; exact Finset.mem_singleton.mp hmem
  -- (7) Deduce `G.outDeg 0 = k` and `G.inDeg 0 = 1`, hence `G.deg 0 = 2 * m + 1`!
  choose leaf0 hleaf0_prop hleaf0_uniq using hex_unique_leaf0
  have hleaf0_inj : Function.Injective leaf0 := by
    intro i j hij
    by_contra hne
    have h1 := (hleaf0_prop i).2.1
    have h2 := (hleaf0_prop j).2.2 i hne
    rw [hij] at h1; linarith [inv_pos.mpr hk_pos]
  have hout0_eq : G.outEdges 0 = Finset.univ.image leaf0 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro heOut
      have heG := (mem_outEdges_iff.mp heOut).1
      have he1 := (mem_outEdges_iff.mp heOut).2
      rcases hedge_class e heG with ⟨hall, _, _⟩ | ⟨i₀, hi₀, hfj, _, _⟩
      · exfalso
        have htr := htrunk_geom e heG hall
        have h0 : ⟪e.1, eLast d hd⟫_ℝ = 0 := by rw [he1, inner_zero_left]
        linarith [htr.2.2.2.1, htr.2.2.2.2]
      · exact ⟨i₀, (hleaf0_uniq i₀ e ⟨heOut, hi₀, hfj⟩).symm⟩
    · rintro ⟨i, rfl⟩; exact (hleaf0_prop i).1
  have houtDeg0 : G.outDeg 0 = k := by
    unfold GSNetwork.outDeg
    rw [hout0_eq, Finset.card_image_of_injective _ hleaf0_inj, Finset.card_univ, Fintype.card_fin]
  have houtFlow0 : ∑ e ∈ G.outEdges 0, G.flow e = 1 := by
    rw [hout0_eq, Finset.sum_image (fun i _ j _ h => hleaf0_inj h)]
    have hfl : ∀ i : Fin k, G.flow (leaf0 i) = (k : ℝ)⁻¹ := fun i => by
      have heG := (mem_outEdges_iff.mp (hleaf0_prop i).1).1
      rw [← hf_sum (leaf0 i) heG, Finset.sum_eq_single i]
      · exact (hleaf0_prop i).2.1
      · intro j _ hji; exact (hleaf0_prop i).2.2 j hji
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hfl]
    simp [mul_inv_cancel₀ hk_pos.ne']
  -- Every edge in `G.inEdges 0` MUST be a trunk edge (carrying flow `1`)
  have hin0_trunk : ∀ e ∈ G.inEdges 0, (∀ i, f i e = (k : ℝ)⁻¹) ∧ G.flow e = 1 := by
    intro e heIn
    have heG := (mem_inEdges_iff.mp heIn).1
    have he2 := (mem_inEdges_iff.mp heIn).2
    rcases hedge_class e heG with ⟨hall, hfl, _⟩ | ⟨i₀, hi₀, hfj, _, _⟩
    · exact ⟨hall, hfl⟩
    · exfalso
      have hlf := hleaf_geom i₀ e heG hi₀ hfj
      have h0 : ⟪e.2, v i₀⟫_ℝ = 0 := by rw [he2, inner_zero_left]
      linarith [hlf.2.2.1, hlf.2.2.2.1]
  have hinDeg0 : G.inDeg 0 = 1 := by
    have hnet0 : G.netFlow 0 = 0 := by
      rw [hGadm]; exact starBalance_zero hd hm hp2 hu horth
    rw [netFlow_apply, houtFlow0] at hnet0
    have hinSum : ∑ e ∈ G.inEdges 0, G.flow e = (G.inEdges 0).card := by
      have : ∑ e ∈ G.inEdges 0, G.flow e = ∑ _e ∈ G.inEdges 0, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he => (hin0_trunk e he).2
      rw [this]; simp
    have hcardR : ((G.inEdges 0).card : ℝ) = 1 := by linarith
    unfold GSNetwork.inDeg; exact_mod_cast hcardR
  have hdeg0 : G.deg 0 = 2 * m + 1 := by
    unfold GSNetwork.deg; rw [hinDeg0, houtDeg0]; omega
  refine ⟨hGeq, hdeg0, fun hno2 => ?_⟩
  exact calibration_star_eq_of_no_deg2 hd hm hp2 hu horth hinj G hGadm hGeq f hf_nn hf_sum hf_div
    hedge_class htrunk_geom hleaf_geom leaf0 hleaf0_prop hin0_trunk hinDeg0 hno2

/-! ### 7. Calibration Check: Symmetric 3-Branch Y-Star -/

/-- **Calibration Check (`calibration_degree_three_star`):**
Specializes Lemma 3(2) to `m = 1` (`k = 2`), `u 0 = e_0 ⊥ e_{d-1}`, where `(S)` is vacuous. -/
theorem calibration_degree_three_star_proof (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    ∃ (μ : Rn d →₀ ℝ) (Tstar : GSNetwork d),
      IsSingleSource μ ∧ IsGlobalMinimizer Tstar μ p ∧ IsBranchingPoint Tstar μ 0 ∧
      HasEqualOutMasses Tstar 0 ∧ Tstar.deg 0 = 3 ∧ Tstar.cost p = 1 + (2 : ℝ) ^ (1 - p) ∧
      (∀ G : GSNetwork d, G.Admissible μ → G.cost p ≤ Tstar.cost p →
        G.cost p = Tstar.cost p ∧ G.deg 0 = 3 ∧
        ((∀ v : Rn d, μ v = 0 → G.deg v ≠ 2) → G = Tstar)) := by
  have hp0 : 0 < p := by linarith
  let u : Fin 1 → Rn d := fun _ => basisVec (⟨0, by omega⟩ : Fin d)
  have hu : ∀ j : Fin 1, ‖u j‖ = 1 := fun _ => norm_basisVec ⟨0, by omega⟩
  have horth : ∀ j : Fin 1, ⟪u j, eLast d hd⟫_ℝ = 0 := fun _ =>
    inner_basisVec_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  have hinj : Function.Injective (starVec hd p u) := by
    intro i j hij
    by_contra hne
    have hck1 : ((2 * 1 : ℕ) : ℝ) ^ (p - 1) < 1 := ck_lt_one le_rfl hp2
    have hck0 : 0 < ((2 * 1 : ℕ) : ℝ) ^ (p - 1) := ck_pos le_rfl p
    have hsk_pos : 0 < Real.sqrt (1 - (((2 * 1 : ℕ) : ℝ) ^ (p - 1)) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hdiff : starVec hd p u i - starVec hd p u j =
        Real.sqrt (1 - (((2 * 1 : ℕ) : ℝ) ^ (p - 1)) ^ 2) • (uFull u i - uFull u j) := by
      unfold starVec; dsimp only; rw [smul_sub]; abel
    rw [hij, sub_self] at hdiff
    have hueq : uFull u i = uFull u j :=
      sub_eq_zero.mp (smul_eq_zero.mp hdiff.symm |>.resolve_left hsk_pos.ne')
    have hi2 := i.2; have hj2 := j.2
    have hcase : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
      have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
    have hu0_ne : u 0 ≠ -(u 0) := by
      intro h
      have h2u : (2 : ℝ) • u 0 = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      have hnorm := congrArg norm h2u
      simp [norm_smul, hu 0] at hnorm
    rcases hcase with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have h1 : uFull u i = u 0 := by unfold uFull; simp [hi0]
      have h2 : uFull u j = -u 0 := by unfold uFull; simp [hj1]
      rw [h1, h2] at hueq; exact hu0_ne hueq
    · have h1 : uFull u i = -u 0 := by unfold uFull; simp [hi1]
      have h2 : uFull u j = u 0 := by unfold uFull; simp [hj0]
      rw [h1, h2] at hueq; exact hu0_ne hueq.symm
  have hS : ∀ S : Finset (Fin (2 * 1)), 2 ≤ S.card → S.card ≤ 2 * 1 - 1 →
      ‖∑ i ∈ S, starVec hd p u i‖ < (S.card : ℝ) ^ p := fun _ h1 h2 => by omega
  have hcal := calibration_star_unique_minimizer hd le_rfl hp0 hp2 hu horth hinj hS
  refine ⟨starBalance hd p u, starNetwork hd le_rfl hp2 hu horth hinj,
    starBalance_isSingleSource hd le_rfl p u,
    hcal.1,
    starNetwork_isBranchingPoint hd le_rfl hp2 hu horth hinj,
    starNetwork_hasEqualOutMasses hd le_rfl hp2 hu horth hinj,
    by simpa using starNetwork_deg hd le_rfl hp2 hu horth hinj,
    by simpa using starNetwork_cost hd le_rfl hp2 hu horth hinj,
    fun G hGadm hGle => ?_⟩
  have h := hcal.2 G hGadm hGle
  exact ⟨h.1, by simpa using h.2.1, h.2.2⟩

end GilbertSteiner.Calibration
