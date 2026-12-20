import RenewableSelfRevision.ReturnTime.Histories
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {S Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] {μ : Measure Ω}
  {K Z : Rows S} {X : ℕ → Ω → S} {A : ℕ → Set Ω}
  {P : Chain S} {h : Mass S} {C : Calendar S}

theorem finite_word (p w : ℕ → ℝ≥0∞) {m : ℕ} (h : w 0 = 1)
    (hp : ∀ i < m, 0 < p i)
    (he : ∀ i < m, w (i+1) = w i * p i) :
    0 < w m := by
  induction m with
  | zero => rw [h];exact zero_lt_one
  | succ m ih =>
    rw [he _ (Nat.lt_succ_self _)]
    exact ENNReal.mul_pos (ih (fun _ hi => hp _ (by omega)) (fun _ hi => he _ (by omega))).ne'
      (hp _ (Nat.lt_succ_self _)).ne'

theorem strict_word (D : Drift P h) (x : S) (p w : ℕ → ℝ≥0∞) {m : ℕ}
    (hw : w 0 = 1) (hp : ∀ i < m, 0 < p i) (hs : ∀ i < m, w (i+1) = w i*p i)
    (hu : K x x ≤ 1) (he : Z x x + w m * take h x ≤ K x x) :
    Z x x < K x x := by
  have hh : 0 < take h x := ENNReal.div_pos (D.positive x).ne'
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,D.holding x⟩).ne
  have ht : Z x x < ⊤ := (le_self_add.trans (he.trans hu)).trans_lt ENNReal.one_lt_top
  simpa only [add_zero] using ((ENNReal.add_lt_add_iff_left ht.ne).mpr
    (ENNReal.mul_pos (finite_word p w hw hp hs).ne' hh.ne')).trans_le he

theorem renewable [Countable S] [IsFiniteMeasure μ] (D : Drift P h)
    {ν : S → Measure B} (H : ∀ i, Race C P h i (ν i))
    (O : Observations μ X A Z) (hl : Z ≤ C.observed)
    (x : S) (p w : ℕ → ℝ≥0∞) {m : ℕ}
    (hw : w 0 = 1) (hp : ∀ i < m, 0 < p i) (hs : ∀ i < m, w (i+1) = w i*p i)
    (he : Z x x + w m * take h x ≤ C.observed x x) :
    ∀ᵐ z ∂μ, ∀ n : ℕ, ∃ k : ℕ, z ∈ A (n+k) := by
  have heq : C.observed = sample P h := funext fun i => funext (H i).measured
  have hh : ∀ i j, 0 < C.observed i j := heq.symm ▸ full D
  obtain ⟨hu,hp',ht,_⟩ := C.law_of_time D x heq
  have hs' := strict_word D x p w hw hp hs
    ((ENNReal.le_tsum (f:=C.observed x) x).trans_eq (C.total x)) he
  exact O.infinitely hu hp' (C.fixed ht) hh C.total hl hs'

end RenewableSelfRevision.ReturnTime
