import RenewableSelfRevision.PeriodAudit.Normalize
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

namespace Season
variable (d : Season) {β : ℝ} {x : V} {s : ℝ}
def law (β : ℝ) (s : ℝ) (y : V) : V :=
  fun i => ((if s ≤ d.H then d.a else d.b).gen *ᵥ y) i - β*(y 0+y 1)*y i

theorem solve (hb : 0 < β) (hx : ∀ i, 0 ≤ x i) (n : ℕ) (hs : 0 ≤ s)
    (ht : s ≠ d.H) (i : Fin 2) :
    HasDerivAt (fun t => d.path β x n t i) (d.law β s (d.path β x n s) i) s := by
  let y := d.turn^n *ᵥ x
  have hp := (zero_lt_one.trans_le (d.paid hb hx n hs)).ne'
  have he : HasDerivAt (d.total β x n) (d.load β y s) s :=
    (d.derivative β y s).const_add (1 + d.accumulated β x n)
  have h := (d.flow y s i ht).div he hp
  convert h using 1
  simp only [law,path,load,y,mulVec,dotProduct,Fin.sum_univ_two]
  field_simp

theorem values (x : V) (β : ℝ) (n : ℕ) (s : ℝ) :
    d.partialLoad β (d.turn ^ n *ᵥ x) s =
    large d.turn^n * d.partialLoad β (head d.turn x) s +
    small d.turn^n * d.partialLoad β (tail d.turn x) s := by
  rw [PeriodAudit.split d.edge x,d.cost_linear]
theorem whole (x : V) (β : ℝ) (n : ℕ) :
    d.accumulated β x n =
    d.partialLoad β (head d.turn x) d.T * (∑ j ∈ Finset.range n, large d.turn^j) +
    d.partialLoad β (tail d.turn x) d.T * (∑ j ∈ Finset.range n, small d.turn^j) := by
  unfold accumulated
  simp_rw [d.values x β]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  ring

variable (x : V) (β : ℝ) (t : ℕ → ℝ)
theorem denom (n : ℕ) : d.total β x n (t n) =
    denominator (large d.turn) (small d.turn)
      (d.partialLoad β (head d.turn x) d.T)
      (d.partialLoad β (tail d.turn x) d.T)
      (fun i => d.partialLoad β (head d.turn x) (t i))
      (fun i => d.partialLoad β (tail d.turn x) (t i)) n := by
  rw [total, d.whole x β, d.values x β, denominator, component,add_assoc 1 _ (_ * _)]
theorem top (i : Fin 2) (n : ℕ) :
    d.linear (d.turn^n *ᵥ x) (t n) i =
    component (large d.turn) (small d.turn)
      (fun j => d.linear (head d.turn x) (t j) i)
      (fun j => d.linear (tail d.turn x) (t j) i) n := by
  simp only [linear,component,PeriodAudit.split d.edge x n,mulVec_add,mulVec_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
end Season

end RenewableSelfRevision.PeriodAudit
