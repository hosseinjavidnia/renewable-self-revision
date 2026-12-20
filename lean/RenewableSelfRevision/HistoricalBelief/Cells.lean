import RenewableSelfRevision.HistoricalBelief.Conflict

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Conflict
open Finset
open scoped Classical
variable {H Q M : Type*} [Fintype H] [Fintype Q] [Fintype M]
    (s : H → Q → Bool → ℝ) (w : H → Q → ℝ)

def star := ∑ x,∑ q,w x q * better s x q
def cell (c : H → M) (m : M) (q : Q) (b : Bool) :=
  ∑ x with c x=m,w x q*s x q b

def gross (c : H → M) (d : M → Q → ℝ) :=
  ∑ m,∑ q,blend (cell s w c m q false) (cell s w c m q true) (d m q)

def bestCell (c : H → M) :=
  ∑ m,∑ q,max (cell s w c m q false) (cell s w c m q true)

theorem identity (c : H → M) (d : M → Q → ℝ) :
    star s w - (∑ x,row s w d x (c x)) = gross s w c d := by
  unfold star gross
  rw [←sum_sub_distrib,←sum_fiberwise _ c]
  apply sum_congr rfl
  intro m _
  simp only [row,←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [cell,blend,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  ring

def hard (c : H → M) (x : H) (m : M) : ℝ := if m=c x then 1 else 0
omit [Fintype H] in
theorem hard_law (c : H → M) (x : H) : Predictor.Law (hard c x) :=
  ⟨fun _ => by unfold hard;split <;> norm_num,by simp [hard]⟩

theorem reach (c : H → M) :
    ∃ d : M → Q → ℝ,(∀ m q,d m q ∈ Set.Icc (0:ℝ) 1) ∧
      star s w - randomized s w d (hard c) = bestCell s w c := by
  let d := fun m q => if cell s w c m q false < cell s w c m q true then (1:ℝ) else 0
  refine ⟨d,fun _ _ => by unfold d;split <;> simp,?_⟩
  have he : randomized s w d (hard c)=∑ x,row s w d x (c x) := by
    simp [randomized,hard]
  rw [he,identity,gross,bestCell]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro q _
  unfold d
  split
  · next h => simp [blend,max_eq_right h.le]
  next h => simp [blend,max_eq_left (not_lt.mp h)]

variable [Nonempty M]
theorem sharp :
    ∃ c : H → M, IsGreatest {v | ∃ d e,(∀ x,Predictor.Law (e x)) ∧
      (∀ m q,d m q ∈ Set.Icc (0:ℝ) 1) ∧ v=star s w-randomized s w (M:=M) d e} (bestCell s w c) := by
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (bestCell s w (M:=M)) univ_nonempty
  obtain ⟨d,hd,he⟩ := reach s w c
  refine ⟨c,⟨d,hard c,hard_law c,hd,he.symm⟩,?_⟩
  rintro _ ⟨d',e',he',hd',rfl⟩
  obtain ⟨b,hb⟩ := purify s w d' e' he'
  apply (sub_le_sub_left hb _).trans
  rw [identity]
  exact (sum_le_sum (fun m _ => sum_le_sum (fun q _ => blend_le _ _ _ (hd' m q)))).trans
    (hc b (mem_univ b))

theorem analytic {z : ℝ} :
    (1/2:ℝ)*blend (9/10) (6/10) z+(1/2)*blend (6/10) (9/10) z=3/4 ∧
    (1/2:ℝ)*(9/10-6/10)=3/20 ∧ (9/10:ℝ)-8/100=41/50 := by
  unfold blend
  exact ⟨by ring,by norm_num,by norm_num⟩

end RenewableSelfRevision.HistoricalBelief.Conflict
