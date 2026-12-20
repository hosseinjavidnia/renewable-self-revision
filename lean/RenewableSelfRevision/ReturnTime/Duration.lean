import RenewableSelfRevision.ReturnTime.Green

noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} {P : Chain S} {h : Mass S} {o : S}

theorem first_cycle (D : Drift P h) (o : S) :
    ∃ U : Mass S, U o < ⊤ ∧ h + act P.K (skip o U) ≤ U := by
  obtain ⟨W,_,ha,hb⟩ := D.barrier o
  let U := fun i => if i=o then h o + act P.K W o else W i
  have hh : skip o U ≤ W := by
    intro i
    by_cases he : i=o <;>simp [U,skip,he]
  refine ⟨U,by simpa [U] using ENNReal.add_lt_top.mpr ⟨D.holding o,ha o⟩,?_⟩
  intro i
  change h i + act P.K (skip o U) i ≤ _
  apply (add_le_add_left (act_mono _ hh i) _).trans
  by_cases he : i=o
  · subst i;simp [U]
  simpa [U,he] using hb i he

theorem credit (P : Chain S) (o : S) (U : Mass S) (n : ℕ) :
    dot (P.visits o (n+1)) U = U o + dot (P.visits o n) (act P.K (skip o U)) := by
  rw [Chain.visits,split_left,point_dot,skip_dot,flip]

theorem finite_bill {U : Mass S} (ha : U o < ⊤)
    (hu : h + act P.K (skip o U) ≤ U) (n : ℕ) :
    dot (P.visits o n) U < ⊤ := by
  induction n with
  | zero => simp [dot,Chain.visits]
  | succ n ih =>
    rw [credit,ENNReal.add_lt_top]
    exact ⟨ha,(dot_mono _ (le_trans (le_add_self : act P.K (skip o U) ≤ h+_)
      hu)).trans_lt ih⟩

theorem bill {U : Mass S} (ha : U o < ⊤)
    (hu : h + act P.K (skip o U) ≤ U) (n : ℕ) :
    dot (P.visits o n) h ≤ U o := by
  let p := P.visits o n
  let a := act P.K (skip o U)
  have he : dot p h + dot p a ≤ dot p U := by rw [←split_right]; exact dot_mono _ hu
  have hh : dot p a < ⊤ := lt_of_le_of_lt (le_add_self.trans he) (finite_bill ha hu n)
  apply (ENNReal.add_le_add_iff_right hh.ne).mp
  apply he.trans
  rw [←credit P o U n]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul' (P.increasing o (Nat.le_succ n) i) le_rfl

theorem finite_cycle [Countable S] (D : Drift P h) (o : S) :
    0 < dot (P.green o) h ∧ dot (P.green o) h < ⊤ := by
  obtain ⟨U,ha,hu⟩ := first_cycle D o
  constructor
  · exact lt_of_lt_of_le (ENNReal.mul_pos (P.present o o).ne' (D.positive o).ne')
      (ENNReal.le_tsum (f:=fun i => P.green o i*h i) o)
  unfold Chain.green
  rw [time_total h (P.increasing o)]
  exact (iSup_le (bill ha hu)).trans_lt ha
end RenewableSelfRevision.ReturnTime
