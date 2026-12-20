import RenewableSelfRevision.Admission.Ports
open MeasureTheory ProbabilityTheory Set Real RenewableSelfRevision.Learning
open scoped ENNReal

noncomputable section

namespace RenewableSelfRevision.Admission

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℕ m}
  {ι : Type*}

/-- Work is the outer none. The inner none is the constructor. -/
def live (W w : ℝ) (D d : ι → ℝ) : Option (Option ι) → ℝ
  | none => (w+1)/(W+2)
  | some none => 1
  | some (some j) => (D j-d j)/D j

theorem operative {W w : ℝ} (hw : 0 ≤ w) (hc : w ≤ W)
    {D d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, d i < D i)
    (j : Option (Option ι)) : live W w D d j ∈ Ioc (0:ℝ) 1 := by
  match j with
  | none =>
    have : 0 ≤ W := hw.trans hc
    exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith : 0 < W+2)).mpr
      (by linarith)⟩
  | some none => exact ⟨zero_lt_one, le_rfl⟩
  | some (some i) =>
    have : 0 < D i := (hd i).trans_lt (hl i)
    exact ⟨div_pos (sub_pos.mpr (hl i)) this, (div_le_one this).mpr (sub_le_self _ (hd i))⟩

theorem normalize {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (x+1)/2 ∈ Icc (0:ℝ) 1 ∧ 2*((x+1)/2)-1 = x := by
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,by ring⟩

variable {J : Type*} [Fintype J] [Nonempty J]

def faces : Set (Option J → ℝ) :=
  {y | (∀ i, y i ∈ Icc (0:ℝ) 2) ∧ ∃ j, y (some j) = 0}

def nearest (v : Option J → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => v (some j))

theorem collapse (v : Option J → ℝ) (hv : ∀ i, v i ∈ Ioc (0:ℝ) 1) :
    0 < nearest v ∧
    IsLeast {r : ℝ | ∃ y ∈ faces, dist v y = r} (nearest v) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => v (some j))
  change nearest v = v (some j) at hj
  have hp := (hv (some j)).1
  have lower (y : Option J → ℝ) (hy : y ∈ faces) : nearest v ≤ dist v y := by
    obtain ⟨i,hi⟩ := hy.2
    rw [dist_eq_norm]
    have hl := norm_le_pi_norm (v-y) (some i)
    rw [Pi.sub_apply,hi,sub_zero, Real.norm_eq_abs,abs_of_pos (hv _).1] at hl
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans hl
  refine ⟨hj.symm ▸ hp, ?_, ?_⟩
  · let y := Function.update v (some j) 0
    have hy : y ∈ faces := by
      refine ⟨fun i => ?_,j,Function.update_self ..⟩
      by_cases h : i = some j
      · simp [y,h]
      rw [show y i = v i from Function.update_of_ne h ..]
      exact ⟨(hv i).1.le,(hv i).2.trans (by norm_num)⟩
    refine ⟨y,hy,le_antisymm ?_ (lower y hy)⟩
    rw [dist_eq_norm,hj]
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    intro i
    by_cases h : i = some j
    · simp [y,h,Real.norm_eq_abs,abs_of_pos hp]
    · simpa [y,Function.update_of_ne h] using hp.le
  · rintro r ⟨y,hy,rfl⟩
    exact lower y hy

end RenewableSelfRevision.Admission
