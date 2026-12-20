import RenewableSelfRevision.HistoricalTransitionAudit.Traffic

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Traffic
open HistoricalDynamics Filter Topology Finset ProbabilityTheory MeasureTheory
open scoped ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {N : Network S A}

def lifetime (L : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (L i).indicator (fun _ => (1:ℝ≥0∞)) ω

omit [IsProbabilityMeasure μ] in
theorem tails (L : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (L i)) :
    (∫⁻ ω,lifetime L ω ∂μ)=∑' i,μ (L i) := by
  unfold lifetime
  rw [lintegral_tsum (f:=fun i => (L i).indicator (fun _ => (1:ℝ≥0∞)))
    (fun i => (measurable_const.indicator (hm i)).aemeasurable)]
  simp_rw [lintegral_indicator (hm _),setLIntegral_const,one_mul]

theorem blocks (f : ℕ → ℝ) (hf : Antitone f) (hn : ∀ i, 0≤f i)
    {r : ℝ} (hr : 0<r) (h1 : r<1) {H : ℕ} (h : 0<H)
    (hu : ∀ k, f (k*H) ≤ r^k) (n : ℕ) :
    (∑ i∈range n,f i) ≤ H*(1-r)⁻¹ := by
  have hh (k : ℕ) : (∑ i∈range (k*H),f i) ≤ H*∑ i∈range k,r^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ,mul_add]
      refine add_le_add ih ?_
      calc
        _ ≤ ∑ _i∈range H,r^k :=
          sum_le_sum fun i _ => (hf (Nat.le_add_right _ _)).trans (hu k)
        _ = _ := by simp
  have hm := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_mul_of_pos_right n h)) (fun i _ _ => hn i)
  apply (hm.trans (hh n)).trans
  rw [←tsum_geometric_of_lt_one hr.le h1]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr.le h1).sum_le_tsum _
    (fun _ _ => by positivity)) (Nat.cast_nonneg _)

theorem finite [Nonempty S] (f : Flow N) (L : ℕ → Set Ω) (hm : ∀ i,MeasurableSet (L i))
    (ha : Antitone L) (hl : ∀ i,μ.real (L i)=f.mass i) (he : ∀ i,N.v i≠1) :
    (∫⁻ ω,lifetime L ω ∂μ)<⊤ := by
  obtain ⟨r,hr,h1,hg⟩ := f.decays he
  have hu (k : ℕ) : μ.real (L (k*Fintype.card S)) ≤ r^k := by
    rw [hl]
    refine (hg k).trans (mul_le_of_le_one_left (by positivity) ?_)
    rw [←hl]
    exact measureReal_le_one
  have hf : Antitone (fun i => μ.real (L i)) := fun i j h => measureReal_mono (ha h)
  rw [tails L hm]
  refine lt_of_le_of_lt (ENNReal.tsum_le_of_sum_range_le ?_)
    (ENNReal.ofReal_lt_top (r:=(Fintype.card S:ℝ)*(1-r)⁻¹))
  intro n
  have h := ENNReal.ofReal_le_ofReal (blocks _ hf (fun _ => measureReal_nonneg)
    hr h1 Fintype.card_pos hu n)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at h
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using h

end RenewableSelfRevision.HistoricalTransitionAudit.Traffic
