import RenewableSelfRevision.Sparse.Roots

/-! Reachability and powers, including extinction of all active rows
when the accessible spectral maximum vanishes. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation
open scoped Classical
variable {S : Type*} [Fintype S] (K : Matrix S S ℝ) (u : S → ℝ)

def peak := sSup (insert 0 ((root K) '' {i | active K u i}))

theorem peak_spec :
    IsGreatest (insert 0 ((root K) '' {i | active K u i})) (peak K u) := by
  let A := insert 0 ((root K) '' {i | active K u i})
  have hf : A.Finite := ((Set.toFinite _).image (root K)).insert _
  have hn : hf.toFinset.Nonempty := ⟨0,hf.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image _ id hn
  have hg : IsGreatest A z := ⟨hf.mem_toFinset.mp hz,fun y hy => hmax y (hf.mem_toFinset.mpr hy)⟩
  change IsGreatest A (sSup A)
  rwa [hg.csSup_eq]

theorem peak_nn : 0 ≤ peak K u := (peak_spec K u).2 (Set.mem_insert _ _)

variable {K u} {i j : S} {v : S → ℝ}

theorem root_le (h : active K u i) : root K i ≤ peak K u :=
  (peak_spec K u).2 (Set.mem_insert_of_mem _ ⟨i,h,rfl⟩)

theorem peak_pos (h : 0 < peak K u) : ∃ i, active K u i ∧ root K i = peak K u :=
  ((peak_spec K u).1 : peak K u = 0 ∨ _).resolve_left h.ne'

theorem finite_bound (f : S → ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ i, f i ≤ c := by
  obtain ⟨b,hb⟩ := Finite.bddAbove_range f
  exact ⟨max b 1,one_pos.trans_le (le_max_right _ _),
    fun i => (hb (Set.mem_range_self i)).trans (le_max_left _ _)⟩

theorem finite_ratio (f : S → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, f i ≤ c * v i := by
  obtain ⟨c,hc,h⟩ := finite_bound (fun i => f i / v i)
  exact ⟨c,hc,fun i => (div_le_iff₀ (hv i)).mp (h i)⟩

theorem monotone_vec (nn : NN K) (h : u ≤ v) : K *ᵥ u ≤ K *ᵥ v :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (nn i j)

theorem vec_nn (nn : NN K) (hu : 0 ≤ u) : 0 ≤ K *ᵥ u :=
  fun i => sum_nonneg fun j _ => mul_nonneg (nn i j) (hu j)

variable [DecidableEq S]

def survival (K : Matrix S S ℝ) (u : S → ℝ) (n : ℕ) := u ⬝ᵥ ((K ^ n) *ᵥ 1)

theorem pow_nn (nn : NN K) (n : ℕ) : NN (K ^ n) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (nn k j)

theorem pos_reach (nn : NN K) (n : ℕ) (h : 0 < (K ^ n) i j) : reach K i j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply] at h
    split at h
    · subst j; exact .refl
    simp at h
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨k,_,hp⟩ := (sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (pow_nn nn n i k) (nn k j))).mp h
    exact (ih (pos_of_mul_pos_left hp (nn _ _))).tail (pos_of_mul_pos_right hp (pow_nn nn n _ _))

theorem reach_pos (nn : NN K) (h : reach K i j) : ∃ n : ℕ, 0 < (K ^ n) i j := by
  induction h with
  | refl => exact ⟨0,by simp⟩
  | @tail j k _ he ih =>
    obtain ⟨n,hp⟩ := ih
    refine ⟨n+1,?_⟩
    rw [pow_succ,Matrix.mul_apply]
    exact sum_pos' (fun s _ => mul_nonneg (pow_nn nn n _ _) (nn _ _))
      ⟨j,mem_univ _,mul_pos hp he⟩

theorem survival_nn (nn : NN K) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ survival K u n :=
  sum_nonneg fun i _ => mul_nonneg (hu i) (vec_nn (pow_nn nn n) (u:=1) (fun _ => one_pos.le) i)

theorem zero_rows (nn : NN K) (hz : peak K u = 0) (n : ℕ) (hi : active K u i)
    (hn : height K i ≤ n) : ((K ^ n) *ᵥ 1) i = 0 := by
  induction n generalizing i with
  | zero => exact False.elim ((height_pos K i).not_ge hn)
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec]
    refine sum_eq_zero fun j _ => ?_
    dsimp only
    rcases (nn i j).eq_or_lt with he|hp
    · rw [←he,zero_mul]
    have hj : reach K i j := .single hp
    have hl := height_lt hj (fun h => (root_positive nn h hp).not_ge
      ((root_le hi).trans_eq hz))
    rw [ih (active_next hi hj) (by omega),mul_zero]

theorem zero_peak (nn : NN K) (hu : 0 ≤ u) (hz : peak K u = 0)
    (n : ℕ) (hn : Fintype.card S ≤ n) : survival K u n = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rcases (show 0 ≤ u i from hu i).eq_or_lt with he|hp
  · rw [←he,zero_mul]
  rw [zero_rows nn hz n (i:=i) ⟨i,hp,.refl⟩ ((height_le _ _).trans hn),mul_zero]

end RenewableSelfRevision.Sparse
