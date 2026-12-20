import RenewableSelfRevision.Supply.Rows

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E J : Type*} [Fintype S] [Fintype E] {G : Graph S E} {D : Set E}
  {g : E → J → ℝ} {a r : ℝ} {x : E → ℝ}

theorem optimum (G : Graph S E) (h : (feasible g D).Nonempty) :
    ∃ x ∈ feasible g D, ∀ y ∈ feasible g D, G.entropy y ≤ G.entropy x :=
  (feasible_compact g D).exists_isMaxOn h G.entropy_continuous.continuousOn

variable [Fintype J]

theorem strong (hx : x ∈ feasible g D) (hc : ∀ y ∈ feasible g D, exp (G.entropy y) < a) :
    ∃ w : J → ℝ, 0 ≤ w ∧ ∀ i, G.out (priced G D (charge g w)) i < a := by
  have ha := (exp_pos _).trans (hc _ hx)
  obtain ⟨w,hw,hu⟩ := separator (G:=G) hx fun y hy => (lt_log_iff_exp_lt ha).mpr (hc _ hy)
  refine ⟨w,hw,fun i => ?_⟩
  by_contra! h
  have ht := ha.trans_le h
  obtain ⟨y,hy,he⟩ := row_lower i ht
  have hh := hu y hy
  rw [he] at hh
  exact hh.not_ge (log_le_log ha h)

theorem weak (hx : x ∈ feasible g D) {w : J → ℝ} (hw : 0 ≤ w) (ha : 0 < a)
    (hu : ∀ i, G.out (priced G D (charge g w)) i ≤ a) : exp (G.entropy x) ≤ a := by
  apply (le_log_iff_exp_le ha).mp
  have h := row_upper hx.1 ha hu
  rw [total_charge] at h
  exact (le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (hw j) (hx.2 j))).trans h

/-- Infimum of the positive row ceilings is the infimum of the row maxima. -/
theorem dual (hx : x ∈ feasible g D) (hc : ∀ y ∈ feasible g D, G.entropy y ≤ G.entropy x) :
    IsGLB {r : ℝ | 0 < r ∧ ∃ w, 0 ≤ w ∧ ∀ i,
      G.out (priced G D (charge g w)) i ≤ r} (exp (G.entropy x)) := by
  constructor
  · rintro a ⟨ha,w,hw,hu⟩
    exact weak hx hw ha hu
  · intro a h
    by_contra! hlt
    obtain ⟨r,h1,h2⟩ := exists_between hlt
    obtain ⟨w,hw,hu⟩ := strong (G:=G) hx fun y hy => (exp_le_exp.mpr (hc _ hy)).trans_lt h1
    exact h2.not_ge (h (a:=r) ⟨(exp_pos _).trans h1,w,hw,fun i => (hu i).le⟩)

end RenewableSelfRevision.Supply
