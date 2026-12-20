import RenewableSelfRevision.Sparse.Restriction

/-! Equality in Perron comparison propagates the maximizing ratio
along every internal positive edge, including paths across deleted sites. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] {D : Set S} {K : Matrix S S ℝ} {u : S → ℝ} {i : S}

theorem component_required (nn : NN K) (hi : i ∈ D)
    (hr : root K i ≤ root (mask D K) i) : component K i ⊆ D := by
  obtain ⟨v,_,hv,_,he,_⟩ := vectors nn
  obtain ⟨w,_,hw,_,hf,_⟩ := vectors (mask_nn D nn)
  let A := component (mask D K) i
  let C := component K i
  have ha : A ⊆ C := mask_subset D K i
  have hd : A ⊆ D := fun _ h => mask_in h.1 hi
  have hn : (univ.filter fun j => j ∈ A).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,self_mem _ _⟩⟩
  obtain ⟨o,ho,hmax⟩ := exists_max_image _ (fun j => w j / v j) hn
  have ho' : o ∈ A := (mem_filter.mp ho).2
  let M := w o / v o
  have hm : 0 < M := div_pos (hw _) (hv _)
  have hb (j : S) (hj : j ∈ A) : w j ≤ M * v j :=
    (div_le_iff₀ (hv j)).mp (hmax _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have hs (j : S) (hj : j ∈ A) (hj' : w j = M * v j) (k : S) (hk : k ∈ C)
      (hp : edge K j k) : k ∈ A ∧ w k = M * v k := by
    have hu : M * rowSum K C v j ≤ rowSum (mask D K) A w j := by
      have h := he j
      have h' := hf j
      rw [component_eq (ha hj),root_eq (ha hj)] at h
      rw [component_eq hj,root_eq hj] at h'
      unfold A C
      rw [h,h',mul_left_comm,←hj']
      exact mul_le_mul_of_nonneg_right hr (hw _).le
    rw [rowSum,rowSum,mul_sum] at hu
    by_contra hx
    apply hu.not_gt
    apply sum_lt_sum
    · intro l _
      by_cases hl : l ∈ A
      · rw [if_pos hl,if_pos (ha hl),mask,Matrix.of_apply,if_pos ⟨hd hj,hd hl⟩,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hb _ hl) (nn _ _)
      rw [if_neg hl]
      split
      · exact mul_nonneg hm.le (mul_nonneg (nn _ _) (hv _).le)
      simp
    · refine ⟨k,mem_univ _,?_⟩
      rw [if_pos hk]
      by_cases h : k ∈ A
      · rw [if_pos h,mask,Matrix.of_apply,if_pos ⟨hd hj,hd h⟩,mul_left_comm]
        exact mul_lt_mul_of_pos_left ((hb k h).lt_of_ne (fun hh => hx ⟨h,hh⟩)) hp
      rw [if_neg h]
      exact mul_pos hm (mul_pos hp (hv _))
  have hh (j : S) (hj : j ∈ C) (h : reach K o j) : j ∈ A ∧ w j = M * v j := by
    induction h with
    | refl => exact ⟨ho',(div_mul_cancel₀ _ (hv o).ne').symm⟩
    | @tail j k h h' ih =>
      have hj' : j ∈ C := ⟨(ha ho').1.trans h,.head h' hj.2⟩
      exact hs _ (ih hj').1 (ih hj').2 _ hj h'
  exact fun j hj => hd (hh _ hj (component_reach (ha ho') hj)).1

theorem mask_root_le (nn : NN K) (hi : i ∈ D) : root (mask D K) i ≤ root K i := by
  by_contra! h
  exact h.ne' (full_root (component_required nn hi h.le))

theorem mask_peak_le (D : Set S) (nn : NN K) (u : S → ℝ) :
    peak (mask D K) (keep D u) ≤ peak K u := by
  rcases (peak_nn (mask D K) (keep D u)).eq_or_lt with hz|hh
  · rw [←hz]; exact peak_nn _ _
  obtain ⟨i,hi,he⟩ := peak_pos hh
  rw [←he]
  exact (mask_root_le nn (mask_active hi).1).trans (root_le (mask_active hi).2)

def retained (D : Set S) (K : Matrix S S ℝ) (u : S → ℝ) :=
  ∃ i, active (mask D K) (keep D u) i ∧ component K i ⊆ D ∧ root K i = peak K u

theorem retained_iff (D : Set S) (nn : NN K) (hp : 0 < peak K u) :
    retained D K u ↔ peak (mask D K) (keep D u) = peak K u := by
  constructor
  · rintro ⟨i,hi,hc,hr⟩
    exact (mask_peak_le D nn u).antisymm (hr ▸ full_root hc ▸ root_le hi)
  intro h
  obtain ⟨i,hi,he⟩ := peak_pos (hp.trans_eq h.symm)
  have hle : root K i ≤ root (mask D K) i := (root_le (mask_active hi).2).trans_eq (he.trans h).symm
  have hc := component_required nn (mask_active hi).1 hle
  exact ⟨i,hi,hc,(full_root hc).symm.trans (he.trans h)⟩

end RenewableSelfRevision.Sparse
