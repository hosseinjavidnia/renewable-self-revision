import RenewableSelfRevision.HistoricalTransitionAudit.Certificate

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Cycles
open HistoricalDynamics MeasureTheory Set Real Finset Filter Topology
open scoped ENNReal Classical
variable {Ω : Type*} (U : ℕ → Set Ω) (h : ℝ)

def pending (n m : ℕ) := {w | ∀ k < m,w ∉ U (n+k)}

def cost (w : Ω) : ℝ≥0∞ :=
  ∑' m,(pending U 0 m).indicator (fun _ => ENNReal.ofReal h) w

theorem beyond (hh : 0 < h) (w : Ω) (n : ℕ) :
    ENNReal.ofReal (n*h) < cost U h w ↔ w ∈ pending U 0 n := by
  let f (m) := (pending U 0 m).indicator (fun _ => ENNReal.ofReal h) w
  constructor
  · contrapose!
    intro hw
    have hz (m) (hm : m ∉ range n) : f m = 0 := by
      exact indicator_of_notMem (s:=pending U 0 m) (a:=w) (fun hu => hw
        (fun k hk => hu _ (hk.trans_le (le_of_not_gt (fun h => hm (mem_range.mpr h)))))) _
    change (∑' i,f i) ≤ _
    rw [tsum_eq_sum hz]
    apply le_trans (sum_le_sum (g:=fun _ => ENNReal.ofReal h) (fun i _ =>
      show f i ≤ ENNReal.ofReal h from by unfold f;rw [Set.indicator];split <;> simp))
    simp [nsmul_eq_mul,ENNReal.ofReal_mul]
  intro hw
  change _ < ∑' i,f i
  have he (m) (hm : m ∈ range (n+1)) : f m = ENNReal.ofReal h :=
    indicator_of_mem (s:=pending U 0 m) (a:=w) (fun k hk => hw _ (hk.trans_le (Nat.le_of_lt_succ (mem_range.mp hm)))) _
  apply lt_of_lt_of_le _ (ENNReal.sum_le_tsum (range (n+1)))
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by push_cast;linarith)

variable [MeasurableSpace Ω] (hm : ∀ i, MeasurableSet (U i))

include hm in
theorem seen (n m : ℕ) : MeasurableSet (pending U n m) := by
  have he : pending U n m = ⋂ k,⋂ _ : k < m,(U (n+k))ᶜ := by ext w;simp [pending]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hm _).compl

include hm in
theorem measured : Measurable (cost U h) :=
  Measurable.ennreal_tsum (fun _ => measurable_const.indicator (seen U hm _ _))

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) (hu : c ≤ 1)

def Tested (U : ℕ → Set Ω) (c : ℝ) (μ : Measure Ω) :=
  ∀ n m, μ.real (pending U n (m+1)) ≤ μ.real (pending U n m)*(1-c)

include hc hu in
theorem estimate (hg : Tested U c μ) (n : ℕ) :
    (∀ m, μ.real (pending U n m) ≤ (1-c)^m) ∧
    Tendsto (fun m => μ.real (pending U n m)) atTop (𝓝 0) ∧
    Summable (fun m => μ.real (pending U n m)) ∧ ∑' m, μ.real (pending U n m) ≤ 1/c :=
  conditionalWindows hc hu (by simp [pending]) (fun _ => measureReal_nonneg) (hg n)

include hc hu in
theorem again (hg : Tested U c μ) :
    ∀ᵐ w ∂μ,∀ n,∃ k,w ∈ U (n+k) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hs : μ.real {w | ¬ ∃ k,w ∈ U (n+k)} ≤ 0 := by
    apply ge_of_tendsto' (estimate U hc hu hg n).2.1
    exact fun m => measureReal_mono (fun _ h k _ hk => h ⟨k,hk⟩)
  exact (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hs measureReal_nonneg) |>.resolve_right (measure_ne_top μ _)

include hm hc hu in
theorem bound (hg : Tested U c μ) (hh : 0 < h) :
    (∫⁻ w,cost U h w ∂μ) ≤ ENNReal.ofReal (h/c) := by
  obtain ⟨_,_,hs,ht⟩ := estimate U hc hu hg 0
  unfold cost
  rw [lintegral_tsum (f:=fun i => (pending U 0 i).indicator (fun _ => ENNReal.ofReal h))
    (fun n => (measurable_const.indicator (seen U hm 0 n)).aemeasurable)]
  simp_rw [lintegral_indicator_const (seen U hm _ _)]
  rw [ENNReal.tsum_mul_left]
  have he (i) : μ (pending U 0 i) = ENNReal.ofReal (μ.real (pending U 0 i)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [he]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs,
    ←ENNReal.ofReal_mul hh.le,div_eq_mul_one_div]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hh.le)

end RenewableSelfRevision.HistoricalTransitionAudit.Cycles
