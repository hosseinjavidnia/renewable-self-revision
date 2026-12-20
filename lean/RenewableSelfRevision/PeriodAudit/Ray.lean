import RenewableSelfRevision.PeriodAudit.Limit
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

variable {U : M} {x y : V}

theorem right (h : strict U) (x : V) :
    U *ᵥ head U x = large U • head U x := by
  obtain ⟨_,hs,he,hp⟩ := roots h
  have hn := sub_pos.mpr hs
  ext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp only [head,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] <;>
    field_simp
  · linarith [congrArg (fun u => u * U 0 0 * x 0) he,congrArg (fun u => u * U 0 1 * x 1) he,
      congrArg (fun u => u*x 0) hp]
  linarith [congrArg (fun u => u * U 1 1 * x 1) he,congrArg (fun u => u * U 1 0 * x 0) he,
      congrArg (fun u => u*x 1) hp]

theorem ray (h : strict U) (hx : base x) (hy : base y) :
    ∃ c : ℝ, 0 < c ∧ head U x = c • head U y := by
  have ha := head_pos h hx 0
  have hb := head_pos h hy 0
  refine ⟨_,div_pos ha hb,?_⟩
  have he (v : V) : U 0 0 * head U v 0 + U 0 1 * head U v 1 = large U * head U v 0 := by
    simpa only [mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] using
      congrFun (right h v) 0
  ext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact (div_mul_cancel₀ _ hb.ne').symm
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp
  apply mul_left_cancel₀ (h.1 0 1).ne'
  linarith [congrArg (fun u => u*head U x 0) (he y),congrArg (fun u => u*head U y 0) (he x)]

namespace Season
variable (d : Season) {β : ℝ} {s : ℝ}
theorem homogeneous (a β : ℝ) (x : V) (s : ℝ) :
    d.partialLoad β (a • x) s = a * d.partialLoad β x s := by
  simpa only [zero_smul,add_zero,zero_mul] using d.cost_linear β a 0 x x s

theorem same (hx : base x) (hy : base y) (β : ℝ) :
    d.cycle β x = d.cycle β y := by
  obtain ⟨c,hc,he⟩ := ray d.edge hx hy
  ext s i
  simp only [cycle,he,d.homogeneous,linear,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_div_assoc c (d.partialLoad β (head d.turn y) d.T),←mul_add,mul_div_mul_left _ _ hc.ne']

theorem alive (hb : 0 < β) (hx : base x) (hs : 0 ≤ s) (i : Fin 2) (hr : 1 < large d.turn) :
    0 < d.cycle β x s i := by
  have hp := head_pos d.edge hx
  exact div_pos (d.above hp hs i) (add_pos_of_pos_of_nonneg
    (div_pos (d.charge_strict hb hp) (sub_pos.mpr hr))
    (d.charge hb (fun j => (hp j).le) hs))

theorem seam (hb : 0 < β) (hx : base x) (hr : 1 < large d.turn) :
    d.cycle β x d.T = d.cycle β x 0 := by
  have hp := d.charge_strict hb (head_pos d.edge hx)
  have he : d.linear (head d.turn x) d.T = large d.turn • head d.turn x := by
    rw [linear,last,right d.edge]
  have hz : d.linear (head d.turn x) 0 = head d.turn x := by rw [linear,first,one_mulVec]
  have h0 : d.partialLoad β (head d.turn x) 0 = 0 := intervalIntegral.integral_same
  ext i
  simp only [cycle,he,hz,h0,add_zero,Pi.smul_apply,smul_eq_mul]
  have hl := sub_pos.mpr hr
  have hn := zero_lt_one.trans hr
  have hu := add_pos (div_pos hp hl) hp
  field_simp
  ring
end Season

end RenewableSelfRevision.PeriodAudit
