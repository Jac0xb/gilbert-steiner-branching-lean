module

public import GilbertSteiner.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Finset.Max

/-!
# Local Optimality (`M-out`, `M-in`), Network Reversal, and Single-Source Acyclicity

Proves the two geometric/graph-theoretic foundations of Theorem 1:
1. **Subset-Merge Local Optimality (`subset_merge_out`, `subset_merge_in`):**
   Every locally optimal Gilbert–Steiner network satisfies
   `‖∑ e ∈ S, (G.flow e)^p • unitDir O e.2‖ ≤ (∑ e ∈ S, G.flow e)^p`
   for all `S ⊆ G.outEdges O` (and symmetrically for `R ⊆ G.inEdges O` via `G.reverse`).
2. **Single-Source Acyclicity (`inDeg_le_one_of_singleSource_globalMinimizer`):**
   Strict concavity of `m ↦ m^p` (`0 < p < 1`) forbids antiparallel edges and undirected cycles
   in any globally optimal network, forcing `G.inDeg O ≤ 1` in any single-source instance.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace GilbertSteiner.LocalOpt

open GilbertSteiner

section BasicHelpers

@[ext]
lemma GSNetwork.ext {d : ℕ} {G₁ G₂ : GSNetwork d} (h : G₁.flow = G₂.flow) : G₁ = G₂ := by
  cases G₁; cases G₂; congr

lemma isGlobalMinimizer_isLocallyOptimal {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (h : IsGlobalMinimizer G μ p) : IsLocallyOptimal G μ p :=
  ⟨h.1, 1, zero_lt_one, fun G' hG' _ => h.2 G' hG'⟩

lemma mem_outEdges_iff {d : ℕ} {G : GSNetwork d} {v : Rn d} {e : Rn d × Rn d} :
    e ∈ G.outEdges v ↔ e ∈ G.flow.support ∧ e.1 = v := by
  unfold GSNetwork.outEdges
  simp only [Finset.mem_filter]

lemma mem_inEdges_iff {d : ℕ} {G : GSNetwork d} {v : Rn d} {e : Rn d × Rn d} :
    e ∈ G.inEdges v ↔ e ∈ G.flow.support ∧ e.2 = v := by
  unfold GSNetwork.inEdges
  simp only [Finset.mem_filter]

lemma mem_vertices_iff {d : ℕ} {G : GSNetwork d} {v : Rn d} :
    v ∈ G.vertices ↔ (∃ w : Rn d, (v, w) ∈ G.flow.support) ∨ (∃ u : Rn d, (u, v) ∈ G.flow.support) := by
  unfold GSNetwork.vertices
  simp only [Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact Or.inl ⟨b, hab⟩
    · exact Or.inr ⟨a, hab⟩
  · rintro (⟨w, hw⟩ | ⟨u, hu⟩)
    · exact Or.inl ⟨v, w, hw, rfl⟩
    · exact Or.inr ⟨u, v, hu, rfl⟩

lemma fst_mem_vertices {d : ℕ} {G : GSNetwork d} {e : Rn d × Rn d} (he : e ∈ G.flow.support) :
    e.1 ∈ G.vertices :=
  mem_vertices_iff.mpr (Or.inl ⟨e.2, he⟩)

lemma snd_mem_vertices {d : ℕ} {G : GSNetwork d} {e : Rn d × Rn d} (he : e ∈ G.flow.support) :
    e.2 ∈ G.vertices :=
  mem_vertices_iff.mpr (Or.inr ⟨e.1, he⟩)

lemma netFlow_apply {d : ℕ} (G : GSNetwork d) (v : Rn d) :
    G.netFlow v = (∑ e ∈ G.outEdges v, G.flow e) - (∑ e ∈ G.inEdges v, G.flow e) := by
  classical
  unfold GSNetwork.netFlow GSNetwork.outEdges GSNetwork.inEdges
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib, Finsupp.single_apply]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> rfl
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> rfl

lemma cost_eq_sum {d : ℕ} (G : GSNetwork d) (p : ℝ) :
    G.cost p = ∑ e ∈ G.flow.support, dist e.1 e.2 * (G.flow e) ^ p :=
  rfl

lemma outEdges_eq_empty_of_inEdges_empty_internal {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ}
    {O : Rn d} (hAdm : G.Admissible μ) (hInt : μ O = 0) (hOut : G.outEdges O = ∅) :
    G.inEdges O = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsum_pos : 0 < ∑ x ∈ G.inEdges O, G.flow x :=
    Finset.sum_pos (fun x hx => G.flow_pos x (mem_inEdges_iff.mp hx).1) ⟨e, he⟩
  have hnf := congrArg (fun f : Rn d →₀ ℝ => f O) hAdm
  rw [netFlow_apply, hOut, Finset.sum_empty, zero_sub, hInt] at hnf
  linarith

/-- Unit direction vector from `x` to `y`. -/
noncomputable def unitDir {d : ℕ} (x y : Rn d) : Rn d :=
  (dist x y)⁻¹ • (y - x)

lemma norm_unitDir {d : ℕ} {x y : Rn d} (h : x ≠ y) : ‖unitDir x y‖ = 1 := by
  unfold unitDir
  have hd : 0 < dist x y := dist_pos.mpr h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    show ‖y - x‖ = dist x y by rw [dist_comm, dist_eq_norm]]
  exact inv_mul_cancel₀ hd.ne'

/-! ### Network Reversal (`G.reverse`) -/

/-- Reversing every edge `(u, v) ↦ (v, u)` of a Gilbert–Steiner network. -/
noncomputable def reverse {d : ℕ} (G : GSNetwork d) : GSNetwork d where
  flow := G.flow.equivMapDomain (Equiv.prodComm (Rn d) (Rn d))
  flow_pos := by
    intro e he
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at he
    rw [Finsupp.equivMapDomain_apply]
    exact G.flow_pos ((Equiv.prodComm _ _).symm e) (Finsupp.mem_support_iff.mpr he)
  non_loop := by
    intro e he
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at he
    have hnl := G.non_loop ((Equiv.prodComm _ _).symm e) (Finsupp.mem_support_iff.mpr he)
    exact hnl.symm

lemma reverse_flow_apply {d : ℕ} (G : GSNetwork d) (e : Rn d × Rn d) :
    (reverse G).flow e = G.flow e.swap := by
  simp [reverse, Finsupp.equivMapDomain_apply]

lemma reverse_support {d : ℕ} (G : GSNetwork d) :
    (reverse G).flow.support = G.flow.support.map (Equiv.prodComm (Rn d) (Rn d)).toEmbedding := by
  ext e
  simp only [Finsupp.mem_support_iff, reverse_flow_apply, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.prodComm_apply]
  constructor
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

lemma reverse_cost {d : ℕ} (G : GSNetwork d) (p : ℝ) : (reverse G).cost p = G.cost p := by
  rw [cost_eq_sum, cost_eq_sum, reverse_support, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, reverse_flow_apply, Prod.swap_swap]
  rw [show dist e.swap.1 e.swap.2 = dist e.1 e.2 by exact dist_comm e.2 e.1]

lemma reverse_netFlow {d : ℕ} (G : GSNetwork d) : (reverse G).netFlow = -G.netFlow := by
  unfold GSNetwork.netFlow
  rw [Finsupp.sum, Finsupp.sum, reverse_support, Finset.sum_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, reverse_flow_apply, Prod.swap_swap,
    Prod.fst_swap, Prod.snd_swap, neg_sub]

lemma reverse_vertices {d : ℕ} (G : GSNetwork d) : (reverse G).vertices = G.vertices := by
  ext v
  simp only [mem_vertices_iff, Finsupp.mem_support_iff, reverse_flow_apply, Prod.swap_prod_mk]
  exact or_comm

lemma reverse_reverse {d : ℕ} (G : GSNetwork d) : reverse (reverse G) = G := by
  ext e
  simp [reverse_flow_apply]

lemma reverse_isLocallyOptimal {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (hG : IsLocallyOptimal G μ p) : IsLocallyOptimal (reverse G) (-μ) p := by
  rcases hG with ⟨hAdm, δ, hδ, hloc⟩
  refine ⟨by rw [GSNetwork.Admissible, reverse_netFlow, hAdm], δ, hδ, ?_⟩
  intro G' hG' hclose
  have hAdm' : (reverse G').Admissible μ := by
    rw [GSNetwork.Admissible, reverse_netFlow, hG', neg_neg]
  have hclose' : ∀ v ∈ (reverse G').vertices, ∃ u ∈ G.vertices, dist v u < δ := by
    intro v hv
    rw [reverse_vertices] at hv
    obtain ⟨u, hu, hdu⟩ := hclose v hv
    rw [reverse_vertices] at hu
    exact ⟨u, hu, hdu⟩
  rw [reverse_cost, ← reverse_cost G']
  exact hloc (reverse G') hAdm' hclose'

lemma reverse_outDeg {d : ℕ} (G : GSNetwork d) (v : Rn d) :
    (reverse G).outDeg v = G.inDeg v := by
  classical
  unfold GSNetwork.outDeg GSNetwork.inDeg
  have heq : (reverse G).outEdges v = (G.inEdges v).image Prod.swap := by
    ext e
    simp only [mem_outEdges_iff, mem_inEdges_iff, Finset.mem_image, Finsupp.mem_support_iff,
      reverse_flow_apply]
    constructor
    · rintro ⟨he, rfl⟩
      exact ⟨e.swap, ⟨he, rfl⟩, Prod.swap_swap e⟩
    · rintro ⟨a, ⟨ha, rfl⟩, rfl⟩
      exact ⟨by simpa using ha, rfl⟩
  rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]

end BasicHelpers

/-! ### Step 1: Subset-Merge Local Optimality (`M-out`) -/

section SubsetMerge

/-- Algebraic identity for Euclidean distance difference (avoids any calculus). -/
private lemma dist_shift_sub_eq {d : ℕ} (O Q w : Rn d) (ε : ℝ) (hw : ‖w‖ = 1) (hOQ : O ≠ Q) :
    dist (O + ε • w) Q - dist O Q =
      ε * (-2 * ⟪Q - O, w⟫_ℝ + ε) / (dist (O + ε • w) Q + dist O Q) := by
  have hden_pos : 0 < dist (O + ε • w) Q + dist O Q :=
    add_pos_of_nonneg_of_pos dist_nonneg (dist_pos.mpr hOQ)
  rw [eq_div_iff hden_pos.ne']
  have hdiff : (dist (O + ε • w) Q - dist O Q) * (dist (O + ε • w) Q + dist O Q) =
      dist (O + ε • w) Q ^ 2 - dist O Q ^ 2 := by ring
  rw [hdiff]
  have h1 : dist (O + ε • w) Q ^ 2 = ‖(Q - O) - ε • w‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm]
    congr 1
    abel
  have h2 : dist O Q ^ 2 = ‖Q - O‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm]
  rw [h1, h2, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs,
    inner_smul_right]
  ring

/-- Helper: finite-sum of `Finsupp.single` evaluated on an element of a disjoint sum. -/
private lemma sum_single_apply {α : Type*} [DecidableEq α] (T : Finset α) (g : α → ℝ) (x : α) :
    (∑ a ∈ T, Finsupp.single a (g a)) x = if x ∈ T then g x else 0 := by
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

/-- Helper: `Finsupp.sum` of a sum of `Finsupp.single` terms with strictly positive coefficients. -/
private lemma finsupp_sum_of_sum_single {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (T : Finset α) (g : α → ℝ) (hg : ∀ a ∈ T, 0 < g a) (h : α → ℝ → β)
    (h0 : ∀ a, h a 0 = 0) :
    (∑ a ∈ T, Finsupp.single a (g a)).sum h = ∑ a ∈ T, h a (g a) := by
  have hsupp : (∑ a ∈ T, Finsupp.single a (g a)).support = T := by
    ext x
    rw [Finsupp.mem_support_iff, sum_single_apply]
    split_ifs with hx
    · exact iff_of_true (hg x hx).ne' hx
    · exact iff_of_false (by simp) hx
  rw [Finsupp.sum, hsupp]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_single_apply, if_pos ha]

/-- **Subset-Merge Local Optimality (`M-out`):** For any locally optimal network `G` with `0 < p`
and any subset `S ⊆ G.outEdges O`,
`‖∑ e ∈ S, (G.flow e) ^ p • unitDir O e.2‖ ≤ (∑ e ∈ S, G.flow e) ^ p`. -/
theorem subset_merge_out {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (hp : 0 < p) (hG : IsLocallyOptimal G μ p) (O : Rn d)
    (S : Finset (Rn d × Rn d)) (hS : S ⊆ G.outEdges O) :
    ‖∑ e ∈ S, (G.flow e) ^ p • unitDir O e.2‖ ≤ (∑ e ∈ S, G.flow e) ^ p := by
  classical
  by_cases hSne : S.Nonempty
  · set V : Rn d := ∑ e ∈ S, (G.flow e) ^ p • unitDir O e.2
    set bS : ℝ := ∑ e ∈ S, G.flow e
    have hbS_pos : 0 < bS :=
      Finset.sum_pos (fun e he => G.flow_pos e (mem_outEdges_iff.mp (hS he)).1) hSne
    by_cases hV0 : V = 0
    · rw [hV0, norm_zero]
      exact Real.rpow_nonneg hbS_pos.le p
    · -- Choose unit vector `w = ‖V‖⁻¹ • V`
      have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      set w : Rn d := ‖V‖⁻¹ • V
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hVn), inv_mul_cancel₀ hVn.ne']
      rcases hG with ⟨hAdm, δ, hδ, hloc⟩
      -- Determine a positive radius `ε₀ ≤ δ` keeping `O + ε • w` outside `G.vertices`
      have hO_mem : O ∈ G.vertices := by
        obtain ⟨e, he⟩ := hSne
        have he' := mem_outEdges_iff.mp (hS he)
        rw [← he'.2]
        exact fst_mem_vertices he'.1
      set U : Finset (Rn d) := G.vertices.erase O
      set r_min : ℝ := if hU : U.Nonempty then U.inf' hU (fun v => dist v O) else 1
      have hr_min_pos : 0 < r_min := by
        dsimp only [r_min]
        split_ifs with hU
        · rw [Finset.lt_inf'_iff]
          intro v hv
          exact dist_pos.mpr (Finset.ne_of_mem_erase hv)
        · exact zero_lt_one
      set ε₀ : ℝ := min δ r_min
      have hε₀ : 0 < ε₀ := lt_min hδ hr_min_pos
      -- Perturbation inequality for every `0 < ε < ε₀`
      let g : ℝ → ℝ := fun ε =>
        bS ^ p + ∑ e ∈ S, (G.flow e) ^ p *
          ((-2 * ⟪e.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) e.2 + dist O e.2))
      have hg_nonneg : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, 0 ≤ g ε := by
        intro ε ⟨hε_pos, hε_lt⟩
        set Oε : Rn d := O + ε • w
        have hdist_Oε : dist Oε O = ε := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hε_pos, hw, mul_one]
        have hOε_ne_O : Oε ≠ O := by
          intro h; rw [h, dist_self] at hdist_Oε; linarith
        have hOε_notMem : Oε ∉ G.vertices := by
          intro hmem
          have hmemU : Oε ∈ U := Finset.mem_erase.mpr ⟨hOε_ne_O, hmem⟩
          have hU : U.Nonempty := ⟨Oε, hmemU⟩
          have hle : r_min ≤ dist Oε O := by
            dsimp only [r_min]; rw [dif_pos hU]
            exact Finset.inf'_le (fun v => dist v O) hmemU
          have : ε < r_min := lt_of_lt_of_le hε_lt (min_le_right _ _)
          linarith
        -- Build perturbed edge set `E' = (G.flow.support \ S) ∪ S.image (Oε, ·.2) ∪ {(O, Oε)}`
        let E_rem : Finset (Rn d × Rn d) := G.flow.support \ S
        let E_sh : Finset (Rn d × Rn d) := S.image (fun e => (Oε, e.2))
        let E_new : Finset (Rn d × Rn d) := E_rem ∪ E_sh ∪ {(O, Oε)}
        let f_new : Rn d × Rn d → ℝ := fun e =>
          if e ∈ E_rem then G.flow e
          else if e.1 = Oε then G.flow (O, e.2)
          else if e = (O, Oε) then bS
          else 0
        have hinj_sh : Set.InjOn (fun e : Rn d × Rn d => (Oε, e.2)) (S : Set (Rn d × Rn d)) := by
          intro e₁ he₁ e₂ he₂ heq
          dsimp only at heq
          have h1 := (mem_outEdges_iff.mp (hS he₁)).2
          have h2 := (mem_outEdges_iff.mp (hS he₂)).2
          exact Prod.ext (h1.trans h2.symm) (Prod.mk.inj heq).2
        have hdisj_rem_sh : Disjoint E_rem E_sh := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he2
          exact hOε_notMem (fst_mem_vertices (Finset.mem_sdiff.mp he1).1)
        have hnotMem_OOε_rem : (O, Oε) ∉ E_rem := fun h =>
          hOε_notMem (snd_mem_vertices (Finset.mem_sdiff.mp h).1)
        have hnotMem_OOε_sh : (O, Oε) ∉ E_sh := by
          intro h
          obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
          exact hOε_ne_O (congrArg Prod.fst heq)
        have hdisj_union_OOε : Disjoint (E_rem ∪ E_sh) {(O, Oε)} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_union]
          rintro (h | h)
          · exact hnotMem_OOε_rem h
          · exact hnotMem_OOε_sh h
        have hf_new_pos : ∀ e ∈ E_new, 0 < f_new e := by
          intro e he
          simp only [E_new, Finset.mem_union, Finset.mem_singleton] at he
          rcases he with (he | he) | rfl
          · dsimp only [f_new]; rw [if_pos he]
            exact G.flow_pos e (Finset.mem_sdiff.mp he).1
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
            have ha' := mem_outEdges_iff.mp (hS ha)
            have hnotrem : (Oε, a.2) ∉ E_rem := fun hr =>
              hOε_notMem (fst_mem_vertices (Finset.mem_sdiff.mp hr).1)
            dsimp only [f_new]
            rw [if_neg hnotrem, if_pos rfl, ← ha'.2]
            exact G.flow_pos a ha'.1
          · dsimp only [f_new]
            rw [if_neg hnotMem_OOε_rem, if_neg hOε_ne_O.symm, if_pos rfl]
            exact hbS_pos
        have hnon_loop_new : ∀ e ∈ E_new, e.1 ≠ e.2 := by
          intro e he
          simp only [E_new, Finset.mem_union, Finset.mem_singleton] at he
          rcases he with (he | he) | rfl
          · exact G.non_loop e (Finset.mem_sdiff.mp he).1
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
            intro heq
            dsimp only at heq
            have ha' := mem_outEdges_iff.mp (hS ha)
            exact hOε_notMem (heq ▸ snd_mem_vertices ha'.1)
          · exact hOε_ne_O.symm
        let flow' : (Rn d × Rn d) →₀ ℝ := ∑ e ∈ E_new, Finsupp.single e (f_new e)
        have hflow'_supp : flow'.support = E_new := by
          ext e
          rw [Finsupp.mem_support_iff, sum_single_apply]
          split_ifs with he
          · exact iff_of_true (hf_new_pos e he).ne' he
          · exact iff_of_false (by simp) he
        let Gε : GSNetwork d := {
          flow := flow'
          flow_pos := fun e he => by
            rw [hflow'_supp] at he
            rw [sum_single_apply, if_pos he]
            exact hf_new_pos e he
          non_loop := fun e he => by
            rw [hflow'_supp] at he
            exact hnon_loop_new e he
        }
        -- Verify `Gε` is admissible for `μ`
        have hGε_adm : Gε.Admissible μ := by
          rw [GSNetwork.Admissible, ← hAdm]
          unfold GSNetwork.netFlow
          change flow'.sum _ = G.flow.sum _
          rw [finsupp_sum_of_sum_single E_new f_new hf_new_pos _ (by intro; simp)]
          rw [Finset.sum_union hdisj_union_OOε, Finset.sum_union hdisj_rem_sh,
            Finset.sum_singleton]
          have hrem : ∑ e ∈ E_rem, (Finsupp.single e.1 (f_new e) - Finsupp.single e.2 (f_new e)) =
              ∑ e ∈ E_rem, (Finsupp.single e.1 (G.flow e) - Finsupp.single e.2 (G.flow e)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            dsimp only [f_new]; rw [if_pos he]
          have hsh : ∑ e ∈ E_sh, (Finsupp.single e.1 (f_new e) - Finsupp.single e.2 (f_new e)) =
              ∑ a ∈ S, (Finsupp.single Oε (G.flow a) - Finsupp.single a.2 (G.flow a)) := by
            rw [Finset.sum_image hinj_sh]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha' := mem_outEdges_iff.mp (hS ha)
            have hnotrem : (Oε, a.2) ∉ E_rem := fun hr =>
              hOε_notMem (fst_mem_vertices (Finset.mem_sdiff.mp hr).1)
            dsimp only [f_new]
            rw [if_neg hnotrem, if_pos rfl, ← ha'.2]
          have hOOε : Finsupp.single O (f_new (O, Oε)) - Finsupp.single Oε (f_new (O, Oε)) =
              Finsupp.single O bS - Finsupp.single Oε bS := by
            dsimp only [f_new]
            rw [if_neg hnotMem_OOε_rem, if_neg hOε_ne_O.symm, if_pos rfl]
          have hS_sub : S ⊆ G.flow.support := fun a ha => (mem_outEdges_iff.mp (hS ha)).1
          have hG_split : G.flow.sum (fun e m => Finsupp.single e.1 m - Finsupp.single e.2 m) =
              (∑ e ∈ E_rem, (Finsupp.single e.1 (G.flow e) - Finsupp.single e.2 (G.flow e))) +
              (∑ a ∈ S, (Finsupp.single O (G.flow a) - Finsupp.single a.2 (G.flow a))) := by
            rw [Finsupp.sum, ← Finset.sum_sdiff hS_sub]
            congr 1
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [(mem_outEdges_iff.mp (hS ha)).2]
          rw [hrem, hsh, hOOε, hG_split]
          have hsum_O : ∑ a ∈ S, Finsupp.single O (G.flow a) = Finsupp.single O bS := by
            ext x; rw [Finsupp.finset_sum_apply]
            simp only [Finsupp.single_apply, bS]
            split_ifs with hOx
            · rfl
            · simp
          have hsum_Oε : ∑ a ∈ S, Finsupp.single Oε (G.flow a) = Finsupp.single Oε bS := by
            ext x; rw [Finsupp.finset_sum_apply]
            simp only [Finsupp.single_apply, bS]
            split_ifs with hOx
            · rfl
            · simp
          simp only [Finset.sum_sub_distrib, hsum_O, hsum_Oε]
          abel
        -- Verify vertex closeness `< δ`
        have hGε_close : ∀ v ∈ Gε.vertices, ∃ u ∈ G.vertices, dist v u < δ := by
          intro v hv
          rw [mem_vertices_iff] at hv
          have hsub_or : v ∈ G.vertices ∨ v = Oε := by
            rcases hv with ⟨w', hw'⟩ | ⟨u', hu'⟩
            · change (v, w') ∈ flow'.support at hw'
              rw [hflow'_supp] at hw'
              simp only [E_new, Finset.mem_union, Finset.mem_singleton] at hw'
              rcases hw' with (h | h) | h
              · exact Or.inl (fst_mem_vertices (Finset.mem_sdiff.mp h).1)
              · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h
                exact Or.inr (congrArg Prod.fst heq).symm
              · have hvO : v = O := congrArg Prod.fst h
                exact Or.inl (hvO ▸ hO_mem)
            · change (u', v) ∈ flow'.support at hu'
              rw [hflow'_supp] at hu'
              simp only [E_new, Finset.mem_union, Finset.mem_singleton] at hu'
              rcases hu' with (h | h) | h
              · exact Or.inl (snd_mem_vertices (Finset.mem_sdiff.mp h).1)
              · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
                have hv_eq : v = a.2 := (congrArg Prod.snd heq).symm
                exact Or.inl (hv_eq ▸ snd_mem_vertices (mem_outEdges_iff.mp (hS ha)).1)
              · exact Or.inr (congrArg Prod.snd h)
          rcases hsub_or with hvG | rfl
          · exact ⟨v, hvG, by rw [dist_self]; exact hδ⟩
          · exact ⟨O, hO_mem, by rw [hdist_Oε]; exact lt_of_lt_of_le hε_lt (min_le_left _ _)⟩
        -- Apply local optimality `G.cost p ≤ Gε.cost p`
        have hcost_le : G.cost p ≤ Gε.cost p := hloc Gε hGε_adm hGε_close
        -- Compute `Gε.cost p` and `G.cost p`
        have hGε_cost : Gε.cost p =
            (∑ e ∈ E_rem, dist e.1 e.2 * (G.flow e) ^ p) +
            (∑ a ∈ S, dist Oε a.2 * (G.flow a) ^ p) + ε * bS ^ p := by
          unfold GSNetwork.cost
          change flow'.sum _ = _
          rw [finsupp_sum_of_sum_single E_new f_new hf_new_pos _ (by intro; simp [Real.zero_rpow hp.ne'])]
          rw [Finset.sum_union hdisj_union_OOε, Finset.sum_union hdisj_rem_sh,
            Finset.sum_singleton]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun e he => ?_
              dsimp only [f_new]; rw [if_pos he]
            · rw [Finset.sum_image hinj_sh]
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha' := mem_outEdges_iff.mp (hS ha)
              have hnotrem : (Oε, a.2) ∉ E_rem := fun hr =>
                hOε_notMem (fst_mem_vertices (Finset.mem_sdiff.mp hr).1)
              dsimp only [f_new]; rw [if_neg hnotrem, if_pos rfl, ← ha'.2]
          · dsimp only [f_new]
            rw [if_neg hnotMem_OOε_rem, if_neg hOε_ne_O.symm, if_pos rfl, dist_comm, hdist_Oε]
        have hG_cost : G.cost p =
            (∑ e ∈ E_rem, dist e.1 e.2 * (G.flow e) ^ p) +
            (∑ a ∈ S, dist O a.2 * (G.flow a) ^ p) := by
          have hS_sub : S ⊆ G.flow.support := fun a ha => (mem_outEdges_iff.mp (hS ha)).1
          rw [cost_eq_sum, ← Finset.sum_sdiff hS_sub]
          congr 1
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(mem_outEdges_iff.mp (hS ha)).2]
        have hdiff_nn : 0 ≤ ε * bS ^ p + ∑ a ∈ S, (dist Oε a.2 - dist O a.2) * (G.flow a) ^ p := by
          rw [hGε_cost, hG_cost] at hcost_le
          have : (∑ a ∈ S, dist Oε a.2 * (G.flow a) ^ p) -
              (∑ a ∈ S, dist O a.2 * (G.flow a) ^ p) =
              ∑ a ∈ S, (dist Oε a.2 - dist O a.2) * (G.flow a) ^ p := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          linarith
        have hfact : ε * g ε = ε * bS ^ p + ∑ a ∈ S, (dist Oε a.2 - dist O a.2) * (G.flow a) ^ p := by
          dsimp only [g]
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := mem_outEdges_iff.mp (hS ha)
          have hOa : O ≠ a.2 := ha'.2 ▸ G.non_loop a ha'.1
          rw [dist_shift_sub_eq O a.2 w ε hw hOa]
          ring
        have hmul_nn : 0 ≤ ε * g ε := hfact ▸ hdiff_nn
        exact nonneg_of_mul_nonneg_right hmul_nn hε_pos
      -- Pass to `ε → 0⁺` via continuity of `g` at `0`
      have hg_cont : ContinuousAt g 0 := by
        refine ContinuousAt.add continuousAt_const ?_
        have hsum_cont : ∀ T : Finset (Rn d × Rn d),
            (∀ a ∈ T, a ∈ S) →
            ContinuousAt (fun ε : ℝ => ∑ a ∈ T, (G.flow a) ^ p *
              ((-2 * ⟪a.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) a.2 + dist O a.2))) 0 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp [continuousAt_const]
          | @insert a T haT ih =>
            intro hTS
            have ha := hTS a (Finset.mem_insert_self a T)
            have ha' := mem_outEdges_iff.mp (hS ha)
            have hOa : O ≠ a.2 := ha'.2 ▸ G.non_loop a ha'.1
            have hnum : ContinuousAt (fun ε : ℝ => -2 * ⟪a.2 - O, w⟫_ℝ + ε) 0 :=
              continuousAt_const.add continuousAt_id
            have hden : ContinuousAt (fun ε : ℝ => dist (O + ε • w) a.2 + dist O a.2) 0 := by
              have hc : Continuous (fun ε : ℝ => dist (O + ε • w) a.2 + dist O a.2) :=
                ((continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const).add
                  continuous_const
              exact hc.continuousAt
            have hden0 : dist (O + (0 : ℝ) • w) a.2 + dist O a.2 ≠ 0 := by
              simp only [zero_smul, add_zero]
              have : 0 < dist O a.2 := dist_pos.mpr hOa
              linarith
            have hterm : ContinuousAt (fun ε : ℝ => (G.flow a) ^ p *
                ((-2 * ⟪a.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) a.2 + dist O a.2))) 0 :=
              continuousAt_const.mul (hnum.div hden hden0)
            have hrest := ih (fun x hx => hTS x (Finset.mem_insert_of_mem hx))
            have hsum_fn : (fun ε : ℝ => ∑ x ∈ insert a T, (G.flow x) ^ p *
                ((-2 * ⟪x.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) x.2 + dist O x.2))) =
                (fun ε : ℝ => (G.flow a) ^ p *
                  ((-2 * ⟪a.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) a.2 + dist O a.2))) +
                (fun ε : ℝ => ∑ x ∈ T, (G.flow x) ^ p *
                  ((-2 * ⟪x.2 - O, w⟫_ℝ + ε) / (dist (O + ε • w) x.2 + dist O x.2))) := by
              ext ε; exact Finset.sum_insert haT
            rw [hsum_fn]
            exact hterm.add hrest
        exact hsum_cont S fun _ h => h
      have hge0 : 0 ≤ g 0 := by
        have htend : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
          hg_cont.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ g ε := by
          filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
          exact hg_nonneg ε hε
        exact ge_of_tendsto htend hev
      -- Simplify `g 0 = bS ^ p - ‖V‖`
      have hg0 : g 0 = bS ^ p - ‖V‖ := by
        dsimp only [g]
        simp only [add_zero, zero_smul]
        have hsum : ∑ a ∈ S, (G.flow a) ^ p *
            ((-2 * ⟪a.2 - O, w⟫_ℝ) / (dist O a.2 + dist O a.2)) = -⟪V, w⟫_ℝ := by
          rw [show ⟪V, w⟫_ℝ = ∑ a ∈ S, (G.flow a) ^ p * ⟪unitDir O a.2, w⟫_ℝ by
            dsimp only [V]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun a _ => by rw [real_inner_smul_left]]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := mem_outEdges_iff.mp (hS ha)
          have hOa : O ≠ a.2 := ha'.2 ▸ G.non_loop a ha'.1
          have hd : dist O a.2 ≠ 0 := (dist_pos.mpr hOa).ne'
          unfold unitDir
          rw [real_inner_smul_left]
          field_simp [hd]
          ring
        rw [hsum]
        have hVw : ⟪V, w⟫_ℝ = ‖V‖ := by
          dsimp only [w]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hVn.ne']
        rw [hVw]; ring
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp [Real.zero_rpow hp.ne']

end SubsetMerge

/-! ### Step 2: Single-Source Undirected Acyclicity (`inDeg ≤ 1`) -/

section SingleSourceAcyclicity

/-- Strict midpoint concavity of `x ↦ x ^ p` for `0 < p < 1`. -/
private lemma rpow_add_sub_lt {p m ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : 0 < m) (hε0 : 0 < ε) (hεm : ε < m) :
    (m + ε) ^ p + (m - ε) ^ p < 2 * m ^ p := by
  have hsc := Real.strictConcaveOn_rpow hp0 hp1
  have hne : m + ε ≠ m - ε := by linarith
  have h := hsc.2 (show (0 : ℝ) ≤ m + ε by linarith) (show (0 : ℝ) ≤ m - ε by linarith) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : (1 / 2 : ℝ) * (m + ε) + (1 / 2 : ℝ) * (m - ε) = m := by ring
  rw [hmid] at h
  linarith

/-- Globally optimal networks (`0 < p < 1`) contain no antiparallel edges `(u, v)` and `(v, u)`. -/
lemma no_antiparallel {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hG : IsGlobalMinimizer G μ p) {u v : Rn d}
    (h1 : (u, v) ∈ G.flow.support) : (v, u) ∉ G.flow.support := by
  classical
  intro h2
  have hne : u ≠ v := G.non_loop (u, v) h1
  have hm1 : 0 < G.flow (u, v) := G.flow_pos (u, v) h1
  have hm2 : 0 < G.flow (v, u) := G.flow_pos (v, u) h2
  set ε : ℝ := min (G.flow (u, v)) (G.flow (v, u)) / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < G.flow (u, v) := by
    have : min (G.flow (u, v)) (G.flow (v, u)) ≤ G.flow (u, v) := min_le_left _ _
    dsimp only [ε]; linarith
  have hε2 : ε < G.flow (v, u) := by
    have : min (G.flow (u, v)) (G.flow (v, u)) ≤ G.flow (v, u) := min_le_right _ _
    dsimp only [ε]; linarith
  let flow' : (Rn d × Rn d) →₀ ℝ :=
    G.flow - Finsupp.single (u, v) ε - Finsupp.single (v, u) ε
  have hflow'_apply : ∀ e, flow' e =
      G.flow e - (if (u, v) = e then ε else 0) - (if (v, u) = e then ε else 0) := by
    intro e; simp [flow', Finsupp.single_apply]
  have hne_pair : (u, v) ≠ (v, u) := fun h => hne (congrArg Prod.fst h)
  have hflow'_supp : flow'.support = G.flow.support := by
    ext e
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hflow'_apply]
    by_cases he1 : (u, v) = e
    · subst he1
      rw [if_pos rfl, if_neg hne_pair.symm, sub_zero]
      exact ⟨fun _ => hm1.ne', fun _ => by linarith⟩
    · by_cases he2 : (v, u) = e
      · subst he2
        rw [if_neg hne_pair, sub_zero, if_pos rfl]
        exact ⟨fun _ => hm2.ne', fun _ => by linarith⟩
      · rw [if_neg he1, if_neg he2, sub_zero, sub_zero]
  let G' : GSNetwork d := {
    flow := flow'
    flow_pos := fun e he => by
      rw [hflow'_supp] at he
      rw [hflow'_apply]
      by_cases he1 : (u, v) = e
      · subst he1; rw [if_pos rfl, if_neg hne_pair.symm, sub_zero]; linarith
      · by_cases he2 : (v, u) = e
        · subst he2; rw [if_neg hne_pair, sub_zero, if_pos rfl]; linarith
        · rw [if_neg he1, if_neg he2, sub_zero, sub_zero]; exact G.flow_pos e he
    non_loop := fun e he => G.non_loop e (hflow'_supp ▸ he)
  }
  have hG'_adm : G'.Admissible μ := by
    rw [GSNetwork.Admissible, ← hG.1]
    unfold GSNetwork.netFlow
    change flow'.sum _ = G.flow.sum _
    rw [Finsupp.sum, Finsupp.sum, hflow'_supp]
    have hsplit : ∀ e ∈ G.flow.support,
        (Finsupp.single e.1 (flow' e) - Finsupp.single e.2 (flow' e)) =
        (Finsupp.single e.1 (G.flow e) - Finsupp.single e.2 (G.flow e)) -
        (if (u, v) = e then Finsupp.single u ε - Finsupp.single v ε else 0) -
        (if (v, u) = e then Finsupp.single v ε - Finsupp.single u ε else 0) := by
      intro e _
      rw [hflow'_apply]
      by_cases he1 : (u, v) = e
      · subst he1
        simp only [ite_true, hne_pair.symm, ite_false, sub_zero, Finsupp.single_sub]
        abel
      · by_cases he2 : (v, u) = e
        · subst he2
          simp only [hne_pair, ite_true, ite_false, sub_zero, Finsupp.single_sub]
          abel
        · simp only [he1, he2, ite_false, sub_zero]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, h1, h2, if_pos]
    abel
  have hcost_lt : G'.cost p < G.cost p := by
    rw [cost_eq_sum, cost_eq_sum]
    change ∑ e ∈ flow'.support, dist e.1 e.2 * (flow' e) ^ p < _
    rw [hflow'_supp]
    refine Finset.sum_lt_sum (fun e he => ?_) ⟨(u, v), h1, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
      refine Real.rpow_le_rpow (by
        have := G'.flow_pos e (hflow'_supp.symm ▸ he); exact this.le) ?_ hp0.le
      rw [hflow'_apply]
      split_ifs <;> linarith
    · refine mul_lt_mul_of_pos_left ?_ (dist_pos.mpr hne)
      rw [hflow'_apply, if_pos rfl, if_neg hne_pair.symm, sub_zero]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hp0
  exact not_lt_of_ge (hG.2 G' hG'_adm) hcost_lt

/-- Undirected adjacency in `G`. -/
def UndirAdj {d : ℕ} (G : GSNetwork d) (u v : Rn d) : Prop :=
  (u, v) ∈ G.flow.support ∨ (v, u) ∈ G.flow.support

/-- Globally optimal networks (`0 < p < 1`) contain no simple undirected cycles of length `≥ 3`. -/
lemma no_undir_cycle {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hG : IsGlobalMinimizer G μ p)
    (L : List (Rn d)) (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length,
      UndirAdj G (L.get i) (L.get ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  classical
  set m := L.length
  have hm3 : 3 ≤ m := hlen
  let nxt : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let u : Fin m → Rn d := fun i => L.get i
  have hu_inj : Function.Injective u := fun i j hij => by
    exact List.Nodup.get_inj_iff hnodup |>.mp hij
  -- For each step `i`, pick the active directed edge `edgeOf i` and its orientation `sgn i ∈ {1, -1}`
  let edgeOf : Fin m → Rn d × Rn d := fun i =>
    if (u i, u (nxt i)) ∈ G.flow.support then (u i, u (nxt i)) else (u (nxt i), u i)
  let sgn : Fin m → ℝ := fun i =>
    if (u i, u (nxt i)) ∈ G.flow.support then 1 else -1
  have hedge_mem : ∀ i : Fin m, edgeOf i ∈ G.flow.support := by
    intro i
    dsimp only [edgeOf]
    split_ifs with h
    · exact h
    · exact (hadj i).resolve_left h
  have hedge_inj : Function.Injective edgeOf := by
    intro i j hij
    -- Check the unordered endpoint sets `{u i, u (nxt i)} = {u j, u (nxt j)}`
    have hset : ({u i, u (nxt i)} : Finset (Rn d)) = {u j, u (nxt j)} := by
      have hpair : ∀ k, ({(edgeOf k).1, (edgeOf k).2} : Finset (Rn d)) = {u k, u (nxt k)} := by
        intro k; dsimp only [edgeOf]; split_ifs
        · rfl
        · exact Finset.pair_comm _ _
      rw [← hpair i, ← hpair j, hij]
    have hmem_j : u j ∈ ({u i, u (nxt i)} : Finset (Rn d)) := by
      rw [hset]; exact Finset.mem_insert_self _ _
    have hmem_nj : u (nxt j) ∈ ({u i, u (nxt i)} : Finset (Rn d)) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_j hmem_nj
    have hn_ne : ∀ k : Fin m, nxt k ≠ k := fun k h => by
      have hv := congrArg Fin.val h
      dsimp only [nxt] at hv
      have hk := k.2
      by_cases hlt : k.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : k.1 + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    rcases hmem_j with hj | hj
    · exact (hu_inj hj).symm
    · have hji : j = nxt i := hu_inj hj
      rcases hmem_nj with hnj | hnj
      · have hnji : nxt j = i := hu_inj hnj
        -- Then `nxt (nxt i) = i`, impossible since `m ≥ 3`
        have hv : ((i.1 + 1) % m + 1) % m = i.1 := by
          have := congrArg Fin.val hnji
          rw [hji] at this
          exact this
        have hi := i.2
        have hmod : (i.1 + 2) % m = i.1 := by
          rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod]
          exact hv
        by_cases hlt : i.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have : (i.1 + 2) % m = i.1 + 2 - m := by
            have : i.1 + 2 - m < m := by omega
            rw [← Nat.mod_eq_of_lt this]
            conv_lhs => rw [show i.1 + 2 = (i.1 + 2 - m) + m by omega]
            rw [Nat.add_mod_right]
          omega
      · exact absurd (hu_inj hnj ▸ hji.symm) (hn_ne j)
  -- Pick `ε = (min_i G.flow (edgeOf i)) / 2 > 0`
  have hm_pos : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm_pos⟩
  have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  set minF : ℝ := Finset.univ.inf' hne_u (fun i => G.flow (edgeOf i))
  have hminF_pos : 0 < minF := by
    dsimp only [minF]
    rw [Finset.lt_inf'_iff hne_u]
    intro i _
    exact G.flow_pos (edgeOf i) (hedge_mem i)
  set ε : ℝ := minF / 2
  have hε0 : 0 < ε := by positivity
  have hε_lt : ∀ i : Fin m, ε < G.flow (edgeOf i) := fun i => by
    have hle : minF ≤ G.flow (edgeOf i) := Finset.inf'_le _ (Finset.mem_univ i)
    dsimp only [ε]; linarith
  -- Define `G_delta (t : ℝ)` for `t = ±ε`
  let mkPert : (t : ℝ) → (|t| ≤ ε) → GSNetwork d := fun t ht =>
    let δf : (Rn d × Rn d) →₀ ℝ := ∑ i : Fin m, Finsupp.single (edgeOf i) (sgn i * t)
    let flow' : (Rn d × Rn d) →₀ ℝ := G.flow + δf
    have hδf_apply : ∀ e, δf e =
        if h : ∃ i : Fin m, edgeOf i = e then sgn (Classical.choose h) * t else 0 := by
      intro e
      rw [Finsupp.finset_sum_apply]
      split_ifs with hex
      · obtain ⟨i, hi⟩ := hex
        have hch : edgeOf (Classical.choose (⟨i, hi⟩ : ∃ i, edgeOf i = e)) = e :=
          Classical.choose_spec (⟨i, hi⟩ : ∃ i, edgeOf i = e)
        set i' := Classical.choose (⟨i, hi⟩ : ∃ i, edgeOf i = e)
        rw [Finset.sum_eq_single i']
        · simp [Finsupp.single_apply, hch]
        · intro j _ hji
          simp only [Finsupp.single_apply]
          rw [if_neg (fun heq => hji (hedge_inj (heq.trans hch.symm)))]
        · intro h; exact absurd (Finset.mem_univ i') h
      · refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Finsupp.single_apply]
        rw [if_neg (fun heq => hex ⟨j, heq⟩)]
    have hflow'_pos : ∀ e ∈ G.flow.support, 0 < flow' e := by
      intro e he
      change 0 < G.flow e + δf e
      rw [hδf_apply]
      split_ifs with hex
      · set i := Classical.choose hex
        have hi : edgeOf i = e := Classical.choose_spec hex
        have habs : |sgn i * t| ≤ ε := by
          rw [abs_mul]
          have hs : |sgn i| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [hs, one_mul]; exact ht
        have hlt := hε_lt i
        rw [hi] at hlt
        linarith [(abs_le.mp habs).1]
      · linarith [G.flow_pos e he]
    have hsupp : flow'.support = G.flow.support := by
      ext e
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      constructor
      · intro hne
        by_contra h0
        have hnot : ¬ ∃ i : Fin m, edgeOf i = e := fun ⟨i, hi⟩ =>
          (Finsupp.mem_support_iff.mp (hi ▸ hedge_mem i)) h0
        have : flow' e = 0 := by
          change G.flow e + δf e = 0
          rw [h0, zero_add, hδf_apply, dif_neg hnot]
        exact hne this
      · intro hne
        exact (hflow'_pos e (Finsupp.mem_support_iff.mpr hne)).ne'
    { flow := flow'
      flow_pos := fun e he => hflow'_pos e (hsupp ▸ he)
      non_loop := fun e he => G.non_loop e (hsupp ▸ he) }
  -- Check admissibility and cost of `mkPert t ht`
  have hmk_supp : ∀ t ht, (mkPert t ht).flow.support = G.flow.support := by
    intro t ht
    ext e
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    dsimp only [mkPert]
    set δf : (Rn d × Rn d) →₀ ℝ := ∑ i : Fin m, Finsupp.single (edgeOf i) (sgn i * t)
    have hδf_zero : ∀ e, G.flow e = 0 → δf e = 0 := fun e h0 => by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : edgeOf j ≠ e := fun heq => (Finsupp.mem_support_iff.mp (heq ▸ hedge_mem j)) h0
      simp [Finsupp.single_apply, hne]
    constructor
    · intro hne h0
      exact hne (by simp [Finsupp.add_apply, h0, hδf_zero e h0])
    · intro hne
      have hpos := (mkPert t ht).flow_pos e
      -- Prove directly `G.flow e + δf e > 0`
      have he : e ∈ G.flow.support := Finsupp.mem_support_iff.mpr hne
      by_cases hex : ∃ i : Fin m, edgeOf i = e
      · obtain ⟨i, rfl⟩ := hex
        have hδe : δf (edgeOf i) = sgn i * t := by
          rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
          · simp [Finsupp.single_apply]
          · intro j _ hji
            simp only [Finsupp.single_apply, if_neg (fun heq => hji (hedge_inj heq))]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hs : |sgn i| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
        have habs : |sgn i * t| ≤ ε := by rw [abs_mul, hs, one_mul]; exact ht
        have hlt := hε_lt i
        change G.flow (edgeOf i) + δf (edgeOf i) ≠ 0
        rw [hδe]
        linarith [(abs_le.mp habs).1]
      · have hδ0 : δf e = 0 := by
          rw [Finsupp.finset_sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [Finsupp.single_apply, if_neg (fun heq => hex ⟨j, heq⟩)]
        change G.flow e + δf e ≠ 0
        rw [hδ0, add_zero]
        exact hne
  have hmk_adm : ∀ t ht, (mkPert t ht).Admissible μ := by
    intro t ht
    rw [GSNetwork.Admissible, ← hG.1]
    unfold GSNetwork.netFlow
    rw [Finsupp.sum, Finsupp.sum, hmk_supp t ht]
    have hsplit : ∀ e ∈ G.flow.support,
        (Finsupp.single e.1 ((mkPert t ht).flow e) - Finsupp.single e.2 ((mkPert t ht).flow e)) =
        (Finsupp.single e.1 (G.flow e) - Finsupp.single e.2 (G.flow e)) +
        (∑ i : Fin m, if edgeOf i = e then
          Finsupp.single (u i) t - Finsupp.single (u (nxt i)) t else 0) := by
      intro e _
      change Finsupp.single e.1 (G.flow e + (∑ i : Fin m, Finsupp.single (edgeOf i) (sgn i * t)) e) -
        Finsupp.single e.2 (G.flow e + (∑ i : Fin m, Finsupp.single (edgeOf i) (sgn i * t)) e) = _
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.single_add, Finsupp.single_apply]
      have hterm : Finsupp.single e.1 (∑ i : Fin m, if edgeOf i = e then sgn i * t else 0) -
          Finsupp.single e.2 (∑ i : Fin m, if edgeOf i = e then sgn i * t else 0) =
          ∑ i : Fin m, if edgeOf i = e then
            Finsupp.single (u i) t - Finsupp.single (u (nxt i)) t else 0 := by
        ext x
        simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
        have h1 : (if e.1 = x then ∑ i : Fin m, if edgeOf i = e then sgn i * t else 0 else 0) =
            ∑ i : Fin m, if edgeOf i = e then (if e.1 = x then sgn i * t else 0) else 0 := by
          split_ifs with h <;> simp
        have h2 : (if e.2 = x then ∑ i : Fin m, if edgeOf i = e then sgn i * t else 0 else 0) =
            ∑ i : Fin m, if edgeOf i = e then (if e.2 = x then sgn i * t else 0) else 0 := by
          split_ifs with h <;> simp
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases heq : edgeOf i = e
        · subst heq
          simp only [ite_true]
          by_cases hdir : (u i, u (nxt i)) ∈ G.flow.support
          · have he1 : (edgeOf i).1 = u i := by dsimp only [edgeOf]; rw [if_pos hdir]
            have he2 : (edgeOf i).2 = u (nxt i) := by dsimp only [edgeOf]; rw [if_pos hdir]
            have hs : sgn i = 1 := by dsimp only [sgn]; rw [if_pos hdir]
            rw [he1, he2, hs, one_mul]
            simp [Finsupp.sub_apply, Finsupp.single_apply]
          · have he1 : (edgeOf i).1 = u (nxt i) := by dsimp only [edgeOf]; rw [if_neg hdir]
            have he2 : (edgeOf i).2 = u i := by dsimp only [edgeOf]; rw [if_neg hdir]
            have hs : sgn i = -1 := by dsimp only [sgn]; rw [if_neg hdir]
            rw [he1, he2, hs]
            simp only [Finsupp.sub_apply, Finsupp.single_apply]
            by_cases h1 : u i = x <;> by_cases h2 : u (nxt i) = x <;> simp [h1, h2] <;> ring
        · simp [heq]
      rw [← hterm]; abel
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hzero : ∑ e ∈ G.flow.support, ∑ i : Fin m,
        (if edgeOf i = e then Finsupp.single (u i) t - Finsupp.single (u (nxt i)) t else 0) = 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin m,
          ∑ e ∈ G.flow.support,
            (if edgeOf i = e then Finsupp.single (u i) t - Finsupp.single (u (nxt i)) t else 0) =
          Finsupp.single (u i) t - Finsupp.single (u (nxt i)) t := fun i => by
        rw [Finset.sum_ite_eq, if_pos (hedge_mem i)]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_sub_distrib]
      have hbij : ∑ i : Fin m, Finsupp.single (u (nxt i)) t =
          ∑ i : Fin m, Finsupp.single (u i) t := by
        refine Fintype.sum_bijective nxt ?_ _ _ (fun _ => rfl)
        refine (Fintype.bijective_iff_injective_and_card nxt).mpr ⟨fun a b hab => ?_, rfl⟩
        have hv := congrArg Fin.val hab
        dsimp only [nxt] at hv
        have ha := a.2; have hb := b.2
        by_cases h1 : a.1 + 1 < m <;> by_cases h2 : b.1 + 1 < m
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
        · have : b.1 + 1 = m := by omega
          rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
        · have : a.1 + 1 = m := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
        · exact Fin.ext (by omega)
      rw [hbij, sub_self]
    rw [hzero, add_zero]
  -- Compare `cost(G_+ε) + cost(G_-ε) < 2 * cost(G)`
  have hε_abs : |ε| ≤ ε := by rw [abs_of_pos hε0]
  have hnε_abs : |-ε| ≤ ε := by rw [abs_neg, abs_of_pos hε0]
  let Gp := mkPert ε hε_abs
  let Gm := mkPert (-ε) hnε_abs
  have hsum_lt : Gp.cost p + Gm.cost p < 2 * G.cost p := by
    rw [cost_eq_sum, cost_eq_sum, cost_eq_sum, hmk_supp ε hε_abs, hmk_supp (-ε) hnε_abs,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun e he => ?_) ⟨edgeOf i0, hedge_mem i0, ?_⟩
    · by_cases hex : ∃ i : Fin m, edgeOf i = e
      · obtain ⟨i, rfl⟩ := hex
        have hfp : Gp.flow (edgeOf i) = G.flow (edgeOf i) + sgn i * ε := by
          change G.flow (edgeOf i) + (∑ j : Fin m, Finsupp.single (edgeOf j) (sgn j * ε)) (edgeOf i) = _
          rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
          · simp [Finsupp.single_apply]
          · intro j _ hji; simp [Finsupp.single_apply, if_neg (fun h => hji (hedge_inj h))]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hfm : Gm.flow (edgeOf i) = G.flow (edgeOf i) + sgn i * (-ε) := by
          change G.flow (edgeOf i) + (∑ j : Fin m, Finsupp.single (edgeOf j) (sgn j * (-ε))) (edgeOf i) = _
          rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
          · simp [Finsupp.single_apply]
          · intro j _ hji; simp [Finsupp.single_apply, if_neg (fun h => hji (hedge_inj h))]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hfp, hfm]
        have hconc := rpow_add_sub_lt hp0 hp1 (G.flow_pos _ he) hε0 (hε_lt i)
        have hpair : (G.flow (edgeOf i) + sgn i * ε) ^ p + (G.flow (edgeOf i) + sgn i * (-ε)) ^ p =
            (G.flow (edgeOf i) + ε) ^ p + (G.flow (edgeOf i) - ε) ^ p := by
          dsimp only [sgn]; split_ifs <;> ring_nf
        have hd0 : 0 ≤ dist (edgeOf i).1 (edgeOf i).2 := dist_nonneg
        nlinarith
      · have hδ0 : ∀ t, (∑ j : Fin m, Finsupp.single (edgeOf j) (sgn j * t)) e = 0 := fun t => by
          rw [Finsupp.finset_sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [Finsupp.single_apply, if_neg (fun h => hex ⟨j, h⟩)]
        have hfp : Gp.flow e = G.flow e := by
          change G.flow e + _ = G.flow e; rw [hδ0 ε, add_zero]
        have hfm : Gm.flow e = G.flow e := by
          change G.flow e + _ = G.flow e; rw [hδ0 (-ε), add_zero]
        rw [hfp, hfm]; linarith
    · have hfp : Gp.flow (edgeOf i0) = G.flow (edgeOf i0) + sgn i0 * ε := by
        change G.flow (edgeOf i0) + (∑ j : Fin m, Finsupp.single (edgeOf j) (sgn j * ε)) (edgeOf i0) = _
        rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i0]
        · simp [Finsupp.single_apply]
        · intro j _ hji; simp [Finsupp.single_apply, if_neg (fun h => hji (hedge_inj h))]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have hfm : Gm.flow (edgeOf i0) = G.flow (edgeOf i0) + sgn i0 * (-ε) := by
        change G.flow (edgeOf i0) + (∑ j : Fin m, Finsupp.single (edgeOf j) (sgn j * (-ε))) (edgeOf i0) = _
        rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i0]
        · simp [Finsupp.single_apply]
        · intro j _ hji; simp [Finsupp.single_apply, if_neg (fun h => hji (hedge_inj h))]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hfp, hfm]
      have hconc := rpow_add_sub_lt hp0 hp1 (G.flow_pos _ (hedge_mem i0)) hε0 (hε_lt i0)
      have hpair : (G.flow (edgeOf i0) + sgn i0 * ε) ^ p + (G.flow (edgeOf i0) + sgn i0 * (-ε)) ^ p =
          (G.flow (edgeOf i0) + ε) ^ p + (G.flow (edgeOf i0) - ε) ^ p := by
        dsimp only [sgn]; split_ifs <;> ring_nf
      have hdpos : 0 < dist (edgeOf i0).1 (edgeOf i0).2 :=
        dist_pos.mpr (G.non_loop _ (hedge_mem i0))
      nlinarith
  have h1 := hG.2 Gp (hmk_adm ε (by rw [abs_of_pos hε0]))
  have h2 := hG.2 Gm (hmk_adm (-ε) (by rw [abs_neg, abs_of_pos hε0]))
  linarith

/-- In a globally optimal network (`0 < p < 1`), there is no directed cycle of length `≥ 2`. -/
private lemma no_dir_walk_closed {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hG : IsGlobalMinimizer G μ p) :
    ∀ (L : List (Rn d)) (hlen : 2 ≤ L.length), L.Nodup →
      (∀ i : Fin L.length,
        (L.get i, L.get ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩) ∈ G.flow.support) →
      False := by
  intro L hlen hnodup hdir
  by_cases h2 : L.length = 2
  · have h0 := hdir ⟨0, by omega⟩
    have h1 := hdir ⟨1, by omega⟩
    have h01 : (0 + 1) % L.length = 1 := by rw [h2]
    have h10 : (1 + 1) % L.length = 0 := by rw [h2]
    simp only [h01] at h0
    simp only [h10] at h1
    exact no_antiparallel hp0 hp1 hG h0 h1
  · exact no_undir_cycle hp0 hp1 hG L (by omega) hnodup (fun i => Or.inl (hdir i))

/-- Backwards tracing in an acyclic finite network: from any vertex `u` with an outgoing edge,
there exists a simple directed path `P` ending at `u` whose starting vertex has `inEdges = ∅`
(hence strictly positive `netFlow`, hence equal to the unique source `s₀`). -/
private lemma exists_simple_dir_path_from_source {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hG : IsGlobalMinimizer G μ p)
    {s₀ : Rn d} (hSS : ∀ x, 0 < μ x → x = s₀) :
    ∀ (u : Rn d), (∃ w, (u, w) ∈ G.flow.support) →
      ∃ P : List (Rn d), P.Nodup ∧ P ≠ [] ∧
        P.head? = some s₀ ∧ P.getLast? = some u ∧
        (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) := by
  classical
  -- Strong induction on the number of remaining vertices not yet visited
  suffices hgen : ∀ (n : ℕ) (P : List (Rn d)) (_hnd : P.Nodup) (hne : P ≠ []),
      (∀ x ∈ P, x ∈ G.vertices) →
      (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) →
      (∃ w, (P.head hne, w) ∈ G.flow.support) →
      G.vertices.card - P.length ≤ n →
      ∃ Q : List (Rn d), Q.Nodup ∧ Q ≠ [] ∧
        Q.head? = some s₀ ∧ Q.getLast? = P.getLast? ∧
        (∀ i (hi : i + 1 < Q.length), (Q[i], Q[i + 1]) ∈ G.flow.support) by
    intro u ⟨w, huw⟩
    have huV : u ∈ G.vertices := fst_mem_vertices huw
    exact hgen G.vertices.card [u] (List.nodup_singleton u) (by simp)
      (by simp [huV]) (by intro i hi; simp at hi) ⟨w, by simpa using huw⟩ (by omega)
  intro n
  induction n with
  | zero =>
    intro P hnd hne hsub hstep hhead hcard
    set x := P.head hne
    by_cases hin : (G.inEdges x).Nonempty
    · obtain ⟨e, he⟩ := hin
      have he' := mem_inEdges_iff.mp he
      have hyV : e.1 ∈ G.vertices := fst_mem_vertices he'.1
      have hP_card : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnd
      have hP_sub : P.toFinset ⊆ G.vertices := fun z hz => hsub z (List.mem_toFinset.mp hz)
      have hle : P.toFinset.card ≤ G.vertices.card := Finset.card_le_card hP_sub
      have heq_set : P.toFinset = G.vertices :=
        Finset.eq_of_subset_of_card_le hP_sub (by omega)
      have hy_mem : e.1 ∈ P := List.mem_toFinset.mp (heq_set.symm ▸ hyV)
      obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
      have hk0 : k ≠ 0 := by
        intro h0; subst h0
        have hP0 : P[0] = x := by simp [x, List.head_eq_getElem_zero]
        exact G.non_loop e he'.1 (hPk.symm.trans (hP0.trans he'.2.symm))
      let C := P.take (k + 1)
      have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
      have hCnd : C.Nodup := hnd.take
      exfalso
      refine no_dir_walk_closed hp0 hp1 hG C (by omega) hCnd ?_
      intro i
      have hi : i.1 < k + 1 := hClen ▸ i.2
      by_cases hlast : i.1 = k
      · have hmod : (i.1 + 1) % C.length = 0 := by
          have : i.1 + 1 = C.length := by omega
          rw [this, Nat.mod_self]
        have h1 : C.get i = e.1 := by
          simp only [C, List.get_eq_getElem, List.getElem_take]
          simpa [hlast] using hPk
        have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = x := by
          simp only [C, List.get_eq_getElem, List.getElem_take, x, List.head_eq_getElem_zero]
          congr 1
        rw [h1, h2, ← he'.2]
        exact he'.1
      · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : C.get i = P[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
        have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[i.1 + 1]'(by omega) := by
          simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
        rw [h1, h2]
        exact hstep i.1 (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hin
      obtain ⟨w, hxw⟩ := hhead
      have hout_pos : 0 < ∑ e ∈ G.outEdges x, G.flow e :=
        Finset.sum_pos (fun e he => G.flow_pos e (mem_outEdges_iff.mp he).1)
          ⟨(x, w), mem_outEdges_iff.mpr ⟨hxw, rfl⟩⟩
      have hμx : 0 < μ x := by
        rw [← hG.1, netFlow_apply, hin, Finset.sum_empty, sub_zero]
        exact hout_pos
      have hxs : P.head hne = s₀ := hSS x hμx
      refine ⟨P, hnd, hne, ?_, rfl, hstep⟩
      rw [List.head?_eq_some_head hne, hxs]
  | succ n ih =>
    intro P hnd hne hsub hstep hhead hcard
    set x := P.head hne
    by_cases hin : (G.inEdges x).Nonempty
    · obtain ⟨e, he⟩ := hin
      have he' := mem_inEdges_iff.mp he
      have hyV : e.1 ∈ G.vertices := fst_mem_vertices he'.1
      by_cases hy_mem : e.1 ∈ P
      · obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hy_mem
        have hk0 : k ≠ 0 := by
          intro h0; subst h0
          have hP0 : P[0] = x := by simp [x, List.head_eq_getElem_zero]
          exact G.non_loop e he'.1 (hPk.symm.trans (hP0.trans he'.2.symm))
        let C := P.take (k + 1)
        have hClen : C.length = k + 1 := List.length_take_of_le (by omega)
        have hCnd : C.Nodup := hnd.take
        exfalso
        refine no_dir_walk_closed hp0 hp1 hG C (by omega) hCnd ?_
        intro i
        have hi : i.1 < k + 1 := hClen ▸ i.2
        by_cases hlast : i.1 = k
        · have hmod : (i.1 + 1) % C.length = 0 := by
            have : i.1 + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          have h1 : C.get i = e.1 := by
            simp only [C, List.get_eq_getElem, List.getElem_take]
            simpa [hlast] using hPk
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = x := by
            simp only [C, List.get_eq_getElem, List.getElem_take, x, List.head_eq_getElem_zero]
            congr 1
          rw [h1, h2, ← he'.2]
          exact he'.1
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C.get i = P[i.1]'(by omega) := by simp [C, List.get_eq_getElem, List.getElem_take]
          have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[i.1 + 1]'(by omega) := by
            simp only [C, List.get_eq_getElem, List.getElem_take]; congr 1
          rw [h1, h2]
          exact hstep i.1 (by omega)
      · let P' := e.1 :: P
        have hnd' : P'.Nodup := List.nodup_cons.mpr ⟨hy_mem, hnd⟩
        have hsub' : ∀ z ∈ P', z ∈ G.vertices := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzP
          · exact hyV
          · exact hsub z hzP
        have hstep' : ∀ i (hi : i + 1 < P'.length), (P'[i], P'[i + 1]) ∈ G.flow.support := by
          intro i hi
          cases i with
          | zero =>
            simp only [P', List.getElem_cons_zero, List.getElem_cons_succ]
            have : P[0]'(by simpa [P'] using hi) = x := by simp [x, List.head_eq_getElem_zero]
            rw [this, ← he'.2]
            exact he'.1
          | succ j =>
            simp only [P', List.getElem_cons_succ]
            exact hstep j (by simpa [P'] using hi)
        have hlast' : P'.getLast? = P.getLast? := by
          cases P with
          | nil => exact absurd rfl hne
          | cons a l => simp [P']
        rw [← hlast']
        exact ih P' hnd' (List.cons_ne_nil _ _) hsub' hstep'
          ⟨x, by change (e.1, x) ∈ G.flow.support; rw [← he'.2]; exact he'.1⟩ (by simp [P']; omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hin
      obtain ⟨w, hxw⟩ := hhead
      have hout_pos : 0 < ∑ e ∈ G.outEdges x, G.flow e :=
        Finset.sum_pos (fun e he => G.flow_pos e (mem_outEdges_iff.mp he).1)
          ⟨(x, w), mem_outEdges_iff.mpr ⟨hxw, rfl⟩⟩
      have hμx : 0 < μ x := by
        rw [← hG.1, netFlow_apply, hin, Finset.sum_empty, sub_zero]
        exact hout_pos
      have hxs : P.head hne = s₀ := hSS x hμx
      refine ⟨P, hnd, hne, ?_, rfl, hstep⟩
      rw [List.head?_eq_some_head hne, hxs]

/-- Pure list-indexing helper: consecutive (wrap-around) pairs of `A ++ [O] ++ B` satisfy
`UndirAdj G` whenever internal pairs of `A` and `B` and the 2-or-3 seam pairs do. -/
private lemma concat_undir_cycle_adj {d : ℕ} {G : GSNetwork d} (O : Rn d)
    (A B : List (Rn d)) (hA1 : 1 ≤ A.length)
    (hA_adj : ∀ k (hk : k + 1 < A.length), UndirAdj G (A[k]'(by omega)) (A[k + 1]'hk))
    (hAO : UndirAdj G (A[A.length - 1]'(by omega)) O)
    (hB_adj : ∀ k (hk : k + 1 < B.length), UndirAdj G (B[k]'(by omega)) (B[k + 1]'hk))
    (hseam0 : B.length = 0 → UndirAdj G O (A[0]'(by omega)))
    (hseam1 : ∀ hB : 0 < B.length, UndirAdj G O (B[0]'hB))
    (hseam2 : ∀ hB : 0 < B.length, UndirAdj G (B[B.length - 1]'(by omega)) (A[0]'(by omega))) :
    ∀ i : Fin (A ++ [O] ++ B).length,
      UndirAdj G ((A ++ [O] ++ B).get i)
        ((A ++ [O] ++ B).get ⟨(i.1 + 1) % (A ++ [O] ++ B).length, Nat.mod_lt _ (by simp)⟩) := by
  set C := A ++ [O] ++ B
  have hClen : C.length = A.length + 1 + B.length := by simp [C]; omega
  have hC_A : ∀ k (hk : k < A.length), C[k]'(by omega) = A[k]'hk := fun k hk => by
    dsimp only [C]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]
  have hC_O : C[A.length]'(by omega) = O := by
    dsimp only [C]; rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
    simp
  have hC_B : ∀ k (hk1 : A.length < k) (hk2 : k < C.length),
      C[k]'hk2 = B[k - A.length - 1]'(by omega) := fun k hk1 hk2 => by
    dsimp only [C]; rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_singleton]; congr 1
  intro i
  have hi : i.1 < A.length + 1 + B.length := hClen ▸ i.2
  change UndirAdj G (C[i.1]'i.2) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  by_cases h1 : i.1 + 1 < A.length
  · have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i.1 + 1]'(by omega) := by
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    rw [hn, hC_A i.1 (by omega), hC_A (i.1 + 1) h1]
    exact hA_adj i.1 h1
  · by_cases h2 : i.1 + 1 = A.length
    · have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[A.length]'(by omega) := by
        congr 1; rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      have hAi : A[i.1]'(by omega) = A[A.length - 1]'(by omega) := by congr 1; omega
      rw [hn, hC_A i.1 (by omega), hC_O, hAi]
      exact hAO
    · by_cases h3 : i.1 = A.length
      · have hCi : C[i.1]'i.2 = O := by
          have : C[i.1]'i.2 = C[A.length]'(by omega) := by congr 1
          rw [this, hC_O]
        by_cases hB0 : B.length = 0
        · have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[0]'(by omega) := by
            congr 1
            have : i.1 + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          rw [hn, hCi, hC_A 0 (by omega)]
          exact hseam0 hB0
        · have hBpos : 0 < B.length := Nat.pos_of_ne_zero hB0
          have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[A.length + 1]'(by omega) := by
            congr 1; rw [h3]; exact Nat.mod_eq_of_lt (by omega)
          rw [hn, hCi, hC_B (A.length + 1) (by omega) (by omega)]
          have hB0' : B[A.length + 1 - A.length - 1]'(by omega) = B[0]'hBpos := by congr 1; omega
          rw [hB0']
          exact hseam1 hBpos
      · by_cases h4 : i.1 + 1 = C.length
        · have hBpos : 0 < B.length := by omega
          have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[0]'(by omega) := by
            congr 1; rw [h4, Nat.mod_self]
          rw [hn, hC_B i.1 (by omega) i.2, hC_A 0 (by omega)]
          have hBl : B[i.1 - A.length - 1]'(by omega) = B[B.length - 1]'(by omega) := by congr 1; omega
          rw [hBl]
          exact hseam2 hBpos
        · have hn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i.1 + 1]'(by omega) := by
            congr 1; exact Nat.mod_eq_of_lt (by omega)
          rw [hn, hC_B i.1 (by omega) i.2, hC_B (i.1 + 1) (by omega) (by omega)]
          have hidx : i.1 + 1 - A.length - 1 = (i.1 - A.length - 1) + 1 := by omega
          have hB2 : B[i.1 + 1 - A.length - 1]'(by omega) = B[(i.1 - A.length - 1) + 1]'(by omega) := by
            congr 1
          rw [hB2]
          exact hB_adj (i.1 - A.length - 1) (by omega)

/-- **Single-Source Tree In-Degree Bound:** Every vertex `O` in a globally optimal single-source
Gilbert–Steiner network (`0 < p < 1`) satisfies `G.inDeg O ≤ 1`. -/
theorem inDeg_le_one_of_singleSource_globalMinimizer {d : ℕ} {G : GSNetwork d} {μ : Rn d →₀ ℝ}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hSS : IsSingleSource μ) (hG : IsGlobalMinimizer G μ p) (O : Rn d) :
    G.inDeg O ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ (G.inEdges O).card := by unfold GSNetwork.inDeg at hgt; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.inEdges O).card)
  have he₁' := mem_inEdges_iff.mp he₁
  have he₂' := mem_inEdges_iff.mp he₂
  have hu_ne : e₁.1 ≠ e₂.1 := fun h => hne (Prod.ext h (he₁'.2.trans he₂'.2.symm))
  obtain ⟨s₀, hs₀⟩ := hSS
  obtain ⟨P₁, hnd₁, hne₁, hhead₁, hlast₁, hstep₁⟩ :=
    exists_simple_dir_path_from_source hp0 hp1 hG hs₀ e₁.1 ⟨O, he₁'.2 ▸ he₁'.1⟩
  obtain ⟨P₂, hnd₂, hne₂, hhead₂, hlast₂, hstep₂⟩ :=
    exists_simple_dir_path_from_source hp0 hp1 hG hs₀ e₂.1 ⟨O, he₂'.2 ▸ he₂'.1⟩
  -- Neither `P₁` nor `P₂` can contain `O` (else we get a directed cycle!)
  have hO_notMem : ∀ (P : List (Rn d)) (u : Rn d), P.Nodup → P ≠ [] → P.getLast? = some u →
      (u, O) ∈ G.flow.support →
      (∀ i (hi : i + 1 < P.length), (P[i], P[i + 1]) ∈ G.flow.support) → O ∉ P := by
    intro P u hnd hne hlast huO hstep hOin
    obtain ⟨k, hk, hPk⟩ := List.getElem_of_mem hOin
    let C := P.drop k
    have hClen : C.length = P.length - k := List.length_drop
    have hlast_eq : P[P.length - 1]'(by omega) = u := by
      have := @List.getLast?_eq_getElem? _ P
      rw [hlast, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hkl : k < P.length - 1 := by
      by_contra hge
      have hkeq : k = P.length - 1 := by omega
      have : O = u := hPk.symm.trans (hkeq ▸ hlast_eq)
      exact G.non_loop (u, O) huO this.symm
    refine no_dir_walk_closed hp0 hp1 hG C (by omega) hnd.drop ?_
    intro i
    have hi : i.1 < P.length - k := hClen ▸ i.2
    by_cases hlastC : i.1 + 1 = P.length - k
    · have hmod : (i.1 + 1) % C.length = 0 := by
        have : i.1 + 1 = C.length := by omega
        rw [this, Nat.mod_self]
      have h1 : C.get i = u := by
        simp only [C, List.get_eq_getElem, List.getElem_drop]
        have : k + i.1 = P.length - 1 := by omega
        simpa [this] using hlast_eq
      have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = O := by
        simp only [C, List.get_eq_getElem, List.getElem_drop]
        have hzero : (i.1 + 1) % (P.length - k) = 0 := by rw [← hClen, hmod]
        simpa [hzero] using hPk
      rw [h1, h2]; exact huO
    · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : C.get i = P[k + i.1]'(by omega) := by
        simp [C, List.get_eq_getElem, List.getElem_drop]
      have h2 : C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ = P[k + i.1 + 1]'(by omega) := by
        simp only [C, List.get_eq_getElem, List.getElem_drop]
        congr 1
        change k + (i.1 + 1) % C.length = k + i.1 + 1
        rw [hmod]; omega
      rw [h1, h2]
      exact hstep (k + i.1) (by omega)
  have hO1 : O ∉ P₁ := hO_notMem P₁ e₁.1 hnd₁ hne₁ hlast₁ (he₁'.2 ▸ he₁'.1) hstep₁
  have hO2 : O ∉ P₂ := hO_notMem P₂ e₂.1 hnd₂ hne₂ hlast₂ (he₂'.2 ▸ he₂'.1) hstep₂
  -- Pick the largest index `a < P₁.length` with `P₁[a] ∈ P₂`
  let idxSet : Finset (Fin P₁.length) := Finset.univ.filter fun i => P₁[i.1] ∈ P₂
  have h0_mem : (⟨0, List.length_pos_of_ne_nil hne₁⟩ : Fin P₁.length) ∈ idxSet := by
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hP10 : P₁[0]'(List.length_pos_of_ne_nil hne₁) = s₀ := by
      have := List.head?_eq_some_head hne₁
      rw [hhead₁] at this
      have := Option.some.inj this
      simpa [List.head_eq_getElem_zero] using this.symm
    have hP20 : P₂[0]'(List.length_pos_of_ne_nil hne₂) = s₀ := by
      have := List.head?_eq_some_head hne₂
      rw [hhead₂] at this
      have := Option.some.inj this
      simpa [List.head_eq_getElem_zero] using this.symm
    rw [hP10, ← hP20]
    exact List.getElem_mem (List.length_pos_of_ne_nil hne₂)
  set a : Fin P₁.length := idxSet.max' ⟨_, h0_mem⟩
  have ha_mem : P₁[a.1] ∈ P₂ := (Finset.mem_filter.mp (Finset.max'_mem idxSet ⟨_, h0_mem⟩)).2
  have ha_max : ∀ i : Fin P₁.length, a < i → P₁[i.1] ∉ P₂ := by
    intro i hi hmem
    have : i ≤ a := Finset.le_max' idxSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact not_lt_of_ge this hi
  obtain ⟨b, hb_lt, hP2b⟩ := List.getElem_of_mem ha_mem
  -- Define `A := P₁.drop a.1` (starts at `w = P₁[a]`, ends at `e₁.1`) and
  -- `B := (P₂.drop (b + 1)).reverse` (strictly after `w` in `P₂`, reversed, starts at `e₂.1` if nonempty)
  let A := P₁.drop a.1
  let B := (P₂.drop (b + 1)).reverse
  let C := A ++ [O] ++ B
  have hAlen : A.length = P₁.length - a.1 := List.length_drop
  have hBlen : B.length = P₂.length - (b + 1) := by simp [B]
  have hClen : C.length = A.length + 1 + B.length := by simp [C]; omega
  have hP1_last : P₁[P₁.length - 1]'(by have := a.2; omega) = e₁.1 := by
    have := @List.getLast?_eq_getElem? _ P₁
    rw [hlast₁, List.getElem?_eq_getElem (by have := a.2; omega)] at this
    exact Option.some.inj this.symm
  have hP2_last : P₂[P₂.length - 1]'(by omega) = e₂.1 := by
    have := @List.getLast?_eq_getElem? _ P₂
    rw [hlast₂, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  -- Check `C.length ≥ 3`: cannot have both `A.length = 1` and `B.length = 0` since `e₁.1 ≠ e₂.1`
  have hC3 : 3 ≤ C.length := by
    have hA1 : 1 ≤ A.length := by omega
    by_contra hlt
    have hAeq : A.length = 1 := by omega
    have hBeq : B.length = 0 := by omega
    have ha_eq : a.1 = P₁.length - 1 := by omega
    have hb_eq : b = P₂.length - 1 := by omega
    have he1 : P₁[a.1] = e₁.1 := by simpa [ha_eq] using hP1_last
    have he2 : P₂[b] = e₂.1 := by simpa [hb_eq] using hP2_last
    exact hu_ne (he1.symm.trans (hP2b.symm.trans he2))
  -- Check `C.Nodup`
  have hAB_disj : ∀ x ∈ A, x ∉ B := by
    intro x hxA hxB
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxA
    have hj_eq : A[j] = P₁[a.1 + j]'(by omega) := List.getElem_drop
    rw [hj_eq] at hxB
    have hxB' : P₁[a.1 + j]'(by omega) ∈ P₂.drop (b + 1) := List.mem_reverse.mp hxB
    by_cases hj0 : j = 0
    · subst hj0
      have hxB0 : P₁[a.1] ∈ P₂.drop (b + 1) := by simpa using hxB'
      obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hxB0
      have hr_lt : b + 1 + r < P₂.length := by rw [List.length_drop] at hr; omega
      have h1 : P₂[b + 1 + r]'hr_lt = P₂[b] := by
        simpa [List.getElem_drop, hP2b] using hr_eq
      have := (List.Nodup.getElem_inj_iff hnd₂).mp h1
      omega
    · have hmem2 : P₁[a.1 + j]'(by omega) ∈ P₂ := List.mem_of_mem_drop hxB'
      exact ha_max ⟨a.1 + j, by omega⟩ (by show a.1 < a.1 + j; omega) hmem2
  have hCnd : C.Nodup := by
    rw [show C = A ++ ([O] ++ B) by simp [C, List.append_assoc]]
    rw [List.nodup_append]
    refine ⟨hnd₁.drop, ?_, ?_⟩
    · rw [List.singleton_append, List.nodup_cons]
      exact ⟨fun h => hO2 (List.mem_of_mem_drop (List.mem_reverse.mp h)),
        List.nodup_reverse.mpr hnd₂.drop⟩
    · intro x hxA y hyOB heq
      subst heq
      rcases List.mem_cons.mp hyOB with rfl | hxB
      · exact hO1 (List.mem_of_mem_drop hxA)
      · exact hAB_disj x hxA hxB
  -- Verify consecutive pairs of `C` (wrapping around) are `UndirAdj G` via `concat_undir_cycle_adj`
  refine no_undir_cycle hp0 hp1 hG C hC3 hCnd ?_
  refine concat_undir_cycle_adj O A B (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [A, List.getElem_drop, ← add_assoc]
    exact Or.inl (hstep₁ (a.1 + k) (by omega))
  · have hAlast : A[A.length - 1]'(by omega) = e₁.1 := by
      simp only [A, List.getElem_drop, List.length_drop]; rw [← hP1_last]; congr 1; omega
    rw [hAlast]; exact Or.inl (he₁'.2 ▸ he₁'.1)
  · intro k hk
    have hidx : ∃ idx : ℕ, idx + 1 < P₂.length ∧
        b + 1 + (P₂.length - (b + 1) - 1 - k) = idx + 1 ∧
        b + 1 + (P₂.length - (b + 1) - 1 - (k + 1)) = idx :=
      ⟨b + 1 + (P₂.length - (b + 1) - 1 - (k + 1)), by omega, by omega, rfl⟩
    obtain ⟨idx, hidx_lt, h1, h2⟩ := hidx
    have hB1 : B[k]'(by omega) = P₂[idx + 1]'hidx_lt := by
      simp only [B, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1
    have hB2 : B[k + 1]'hk = P₂[idx]'(by omega) := by
      simp only [B, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1
    rw [hB1, hB2]; exact Or.inr (hstep₂ idx hidx_lt)
  · intro hB0
    have hb_eq : b = P₂.length - 1 := by omega
    have hA0 : A[0]'(by omega) = e₂.1 := by
      simp only [A, List.getElem_drop, add_zero, ← hP2b, hb_eq]; exact hP2_last
    rw [hA0]; exact Or.inr (he₂'.2 ▸ he₂'.1)
  · intro hBpos
    have hB0_eq : B[0]'hBpos = e₂.1 := by
      simp only [B, List.getElem_reverse, List.getElem_drop, List.length_drop]
      rw [← hP2_last]; congr 1; omega
    rw [hB0_eq]; exact Or.inr (he₂'.2 ▸ he₂'.1)
  · intro hBpos
    have hA0 : A[0]'(by omega) = P₂[b] := by simp only [A, List.getElem_drop, add_zero, hP2b]
    have hBlast : B[B.length - 1]'(by omega) = P₂[b + 1]'(by omega) := by
      simp only [B, List.getElem_reverse, List.getElem_drop, List.length_reverse, List.length_drop]
      congr 1; omega
    rw [hA0, hBlast]; exact Or.inr (hstep₂ b (by omega))

end SingleSourceAcyclicity

end GilbertSteiner.LocalOpt
