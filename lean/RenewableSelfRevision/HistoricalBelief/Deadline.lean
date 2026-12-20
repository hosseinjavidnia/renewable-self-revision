import RenewableSelfRevision.HistoricalBelief.Path

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Physical
open MeasureTheory Set
open scoped ENNReal Classical
variable {Ω S A O : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A] [Fintype O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Camera S A O} {π : Policy A O}
    {b : Belief S} {J : A → S → ℝ} (F : Physical μ D π b J)

def time (ω : Ω) : ℝ≥0∞ :=
  ∑' i : ℕ,(F.active i).indicator (fun _ => (1:ℝ≥0∞)) ω

def births (n m : ℕ) := ⋃ i ∈ Finset.range m,F.hit (n+i)

omit [IsProbabilityMeasure μ] in
theorem aliveSet (n : ℕ) : MeasurableSet (F.active n) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion (F.cm _)

omit [IsProbabilityMeasure μ] in
theorem exit (n m : ℕ) : F.births n m ∪ F.active (n+m) ⊆ F.active n ∧
    Disjoint (F.births n m) (F.active (n+m)) := by
  constructor
  · exact union_subset
      (iUnion₂_subset fun i _ => (F.pre _).trans (F.nested (Nat.le_add_right n i)))
      (F.nested (Nat.le_add_right n m))
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp hx
  have hh : n+i+1 ≤ n+m := by have := Finset.mem_range.mp hi;omega
  exact Set.disjoint_left.mp (F.stop _) hu (F.nested hh hy)

theorem expected {m : ℕ} (hm : 0 < m) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1)
    (h : ∀ i,μ.real (F.active (i*m))*β ≤ μ.real (F.births (i*m) m)) :
    (∀ i,μ.real (F.active (i*m)) ≤ (1-β)^i) ∧
    (∫⁻ ω,F.time ω ∂μ) ≤ ENNReal.ofReal (m/β) := by
  let p n := μ.real (F.active n)
  have he (i : ℕ) : p ((i+1)*m) ≤ p (i*m)*(1-β) := by
    have hh := measureReal_mono (μ:=μ) (F.exit (i*m) m).1
    rw [measureReal_union (F.exit _ _).2 (F.aliveSet _)] at hh
    unfold p
    rw [Nat.succ_mul]
    linarith [h i]
  have hz : p 0=1 := (F.live 0).trans ((D.finite_law π b 0).trans rfl)
  obtain ⟨hg,hs,ht⟩ := blocks (p:=p) hm hb hu
    (fun _ _ h => measureReal_mono (F.nested h)) hz (fun _ => measureReal_nonneg) he
  refine ⟨hg, le_trans ?_ (ENNReal.ofReal_le_ofReal ht)⟩
  unfold time
  rw [lintegral_tsum (f:=fun i => (F.active i).indicator (fun _ => (1:ℝ≥0∞)))
    (fun n => (measurable_const.indicator (F.aliveSet n)).aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
  apply le_of_eq
  apply tsum_congr
  intro n
  rw [lintegral_indicator (F.aliveSet n),setLIntegral_const,one_mul]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

end RenewableSelfRevision.HistoricalBelief.Physical
