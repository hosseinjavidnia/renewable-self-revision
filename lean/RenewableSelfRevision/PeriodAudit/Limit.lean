import RenewableSelfRevision.PeriodAudit.Solution
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

namespace Season
variable (d : Season) {β : ℝ} {x : V} {s : ℝ}
def phase (d : Season) (t : ℕ → ℝ) := ∀ n, t n ∈ Icc 0 d.T
def cycle (β : ℝ) (x : V) (s : ℝ) (i : Fin 2) :=
  d.linear (head d.turn x) s i /
   (d.partialLoad β (head d.turn x) d.T / (large d.turn-1) +
     d.partialLoad β (head d.turn x) s)

variable {t : ℕ → ℝ}
theorem bound (ht : d.phase t) (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ B, ∀ n, |f (t n)| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=0) (b:=d.T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B,fun n => by simpa using hB _ (ht n)⟩

theorem collapse (hb : 0 < β) (hx : base x) (ht : d.phase t) (i : Fin 2)
    (hr : large d.turn ≤ 1) :
    Tendsto (fun n => d.path β x n (t n) i) atTop (𝓝 0) := by
  obtain ⟨ht',he,_⟩ := roots d.edge
  have hu : small d.turn ∈ Ico (0:ℝ) 1 := ⟨ht'.le,he.trans_le hr⟩
  obtain ⟨A,hA⟩ := d.bound ht _ (d.line (head d.turn x) i)
  obtain ⟨B,hB⟩ := d.bound ht _ (d.line (tail d.turn x) i)
  unfold path
  simp_rw [d.top x t i]
  rcases hr.lt_or_eq with h|h
  · exact extinct ⟨(ht'.trans he).le,h⟩ hu (fun n => (hA n).trans (le_max_left A B))
      (fun n => (hB n).trans (le_max_right A B)) (fun n => d.paid hb hx.nonneg n (ht n).1)
  simp_rw [h]
  refine criticalZero (B:=d.partialLoad β (tail d.turn x) d.T) hu
    (fun n => (hA n).trans (le_max_left A B)) (fun n => (hB n).trans (le_max_right A B))
    (d.charge_strict hb (head_pos d.edge hx)) ?_
  intro n
  rw [total,d.whole,h]
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,←add_assoc]
  exact le_add_of_nonneg_right (d.charge hb (d.on_grid hx.nonneg n) (ht n).1)

theorem attract (hb : 0 < β) (hx : base x) (ht : d.phase t) (i : Fin 2)
    (hr : 1 < large d.turn) :
    Tendsto (fun n => d.path β x n (t n) i - d.cycle β x (t n) i) atTop (𝓝 0) := by
  obtain ⟨ht',he,_⟩ := roots d.edge
  obtain ⟨A,hA⟩ := d.bound ht _ (d.line (head d.turn x) i)
  obtain ⟨B,hB⟩ := d.bound ht _ (d.line (tail d.turn x) i)
  obtain ⟨C,hC⟩ := d.bound ht _ (d.partial_cont β (tail d.turn x))
  let D := max (max A B) C
  have h1 := (le_max_left A B).trans (le_max_left _ C)
  have h2 := (le_max_right A B).trans (le_max_left _ C)
  have h3 := le_max_right (max A B) C
  unfold path cycle
  simp_rw [d.top x t i,d.denom x β t]
  exact supercritical (M:=D) hr ht'.le he (fun n => (hA n).trans h1)
    (fun n => (hB n).trans h2) (fun n => d.charge hb (fun j => (head_pos d.edge hx j).le)
    (ht n).1) (fun n => (hC n).trans h3) (d.charge_strict hb (head_pos d.edge hx)) _
end Season

end RenewableSelfRevision.PeriodAudit
