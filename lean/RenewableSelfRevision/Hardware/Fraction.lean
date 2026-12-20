import RenewableSelfRevision.Hardware.Turns
import RenewableSelfRevision.Hardware.Commission

open Real Set MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Formation
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Hardware.Interrupt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : List (Event Ω)} {k : ℕ}

theorem paid (i : Plant) (h : bound μ i.locked i.upper Set.univ w)
    (hk : k*500 ≤ w.length) :
    let a := 1.008*price 0.1 i.locked i.upper
    a < i.lower ∧ μ.real (passed univ w k) ≤ a^w.length := by
  intro a
  have hb : 0 ≤ i.locked := by cases i <;> norm_num [Plant.locked]
  have hd : 0 ≤ i.upper := by cases i <;> norm_num [Plant.upper]
  refine ⟨by cases i <;> norm_num [a,price,Plant.locked,Plant.upper,Plant.lower],?_⟩
  exact (sparse (z:=0.1) (by norm_num) hb hd h k).trans (rate (by norm_num) (by norm_num)
    (by unfold price;positivity) lever.1 hk)

theorem matched (h : bound μ 0.5 1 Set.univ w) (hk : k*32 ≤ w.length) :
    μ.real (passed univ w k) ≤ (0.774:ℝ)^w.length := by
  have he := (sparse (z:=0.5) (by norm_num) (by norm_num) (by norm_num) h k).trans
    (rate (by norm_num) (by norm_num) (by norm_num [price]) lever.2 hk)
  rw [show 1.032*price 0.5 0.5 1 = 0.774 by norm_num [price]] at he
  exact he

theorem fair {E S T A : Set Ω} (h : μ.real (E ∩ A) = μ.real E/2)
    (he : E ∩ S ⊆ E ∩ A) (hd : Disjoint S T) (ht : MeasurableSet (E ∩ T)) :
    μ.real (E ∩ S) ≤ 0.5 * μ.real E ∧
    μ.real (E ∩ S) + μ.real (E ∩ T) ≤ 1 * μ.real E := by
  refine ⟨(measureReal_mono he).trans (by linarith),?_⟩
  rw [←measureReal_union (hd.mono inter_subset_right inter_subset_right) ht,one_mul]
  exact measureReal_mono (union_subset inter_subset_left inter_subset_left)

variable {S : Type} [MeasurableSpace S]

theorem share (i : Plant) {A : Set Ω} (E : Set S) (hE : MeasurableSet E)
    (K : Kernel S S) (ν : Measure S) (hn : 0 < ν.real E)
    (hK : ∀ x ∈ E, ENNReal.ofReal i.lower ≤ K x E)
    (ht : RenewableSelfRevision.Renewal.advance (List.replicate w.length K) ν E ≤ μ A)
    (h : bound μ 0.5 1 Set.univ w) (hk : k*32 ≤ w.length) :
    μ.real (passed univ w k) / μ.real A ≤
      (ν.real E)⁻¹*(0.774/i.lower)^w.length := by
  have hp := i.bounds.1
  have he := i.prescribed E hE (fun _ => K) ν (List.replicate w.length false)
    (fun _ => hK)
  simp only [List.length_replicate,List.map_replicate] at he
  have hs := ENNReal.toReal_mono (measure_ne_top μ A) (he.trans ht)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le] at hs
  have hu : ν.real E * i.lower^w.length ≤ μ.real A := hs
  refine (div_le_div_of_nonneg_right (matched h hk) (show 0 ≤ μ.real A from measureReal_nonneg)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans_eq ?_
  rw [div_pow];ring

theorem vanishing (i : Plant) (a : ℝ) :
    Tendsto (fun n : ℕ => a⁻¹*(0.774/i.lower)^n) atTop (𝓝 0) := by
  have hp := i.bounds.1
  have he : 0.774 < i.lower := by cases i <;> norm_num [Plant.lower]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 0.774/i.lower by positivity) ((div_lt_one hp).mpr he)).const_mul a⁻¹

end RenewableSelfRevision.Hardware.Interrupt
