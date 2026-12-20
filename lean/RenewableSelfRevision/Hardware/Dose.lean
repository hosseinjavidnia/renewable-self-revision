import RenewableSelfRevision.Hardware.Interrupt

open Set Real MeasureTheory RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Hardware.Interrupt

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ]
    {δ h l : ℝ}

/-- The regular reference has fresh terminal outcomes in symmetric
worlds conditioned on the already coupled prefixes. -/
theorem reference {S T E : Set Ω} (hs : S ⊆ T ∪ E) (hd : μ.real E ≤ δ)
    (a : Ξ → Pair) (r : Bool → Ξ → ℝ)
    (hi : ∀ b, Integrable (r b) ν)
    (hv : Integrable (fun ω => value h l (a ω)) ν)
    (ht : μ.real T = ((∫ ω, r true ω ∂ν)+(∫ ω, r false ω ∂ν))/2)
    (hp : ∀ ω, r true ω ≤ live h l true (a ω).1)
    (hm : ∀ ω, r false ω ≤ live h l false (a ω).2) :
    μ.real S ≤ δ + ∫ ω, value h l (a ω) ∂ν := by
  have he : ∫ ω, (r true ω + r false ω)/2 ∂ν ≤ ∫ ω, value h l (a ω) ∂ν :=
    integral_mono (((hi true).add (hi false)).div_const _) hv
      fun ω => div_le_div_of_nonneg_right (add_le_add (hp ω) (hm ω)) (by norm_num)
  rw [integral_div,integral_add (hi true) (hi false),←ht] at he
  rw [add_comm]
  exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans (add_le_add he hd)

/-- Old-setting event is joint with service. Killing after an observed
sign still counts as a missing branch. No conditioning on staying. -/
theorem old_setting {s t : ℝ} (a : Ω → Pair) (b : Bool)
    (hi : Integrable (fun ω => value h l (a ω)) μ)
    (hj : Integrable (fun ω => value h l (keep b (a ω))) μ)
    (ht : t ≤ δ + ∫ ω, value h l (keep b (a ω)) ∂μ)
    (hs : s ≤ δ + ∫ ω, value h l (a ω) ∂μ)
    (hl : 0 ≤ l) (hh : l ≤ h) :
    t ≤ (h+l)/2 + δ ∧ s ≤ h + δ := by
  have ho : ∫ ω, value h l (keep b (a ω)) ∂μ ≤ ∫ _ : Ω, (h+l)/2 ∂μ := by
    refine integral_mono hj (integrable_const _) fun ω => ?_
    cases b
    · exact (cell hl hh (a ω)).2.2.2
    exact (cell hl hh (a ω)).2.2.1
  have hv : ∫ ω, value h l (a ω) ∂μ ≤ ∫ _ : Ω, h ∂μ :=
    integral_mono hi (integrable_const _) fun ω => (cell hl hh (a ω)).2.1
  rw [integral_const,measureReal_univ_eq_one,one_smul] at ho hv
  constructor <;> linarith

theorem catalyst (e a : Bool) :
    race 50 * race (if a = e then 5 else 3) < live 0.819 0.737 e (some a) := by
  rw [live]
  by_cases h : a = e
  · simpa [h] using RenewableSelfRevision.Formation.paired.2.1
  simpa [h] using RenewableSelfRevision.Formation.paired.2.2.1

theorem ports {k B r : ℕ} (hk : k ≤ B) (hB : B < r) (move : Bool) :
    (pays r k (3*r+B) 0 move ↔ move = true) ∧
    (pays r k (2*r+B) r move ↔ move = false) := by
  cases move <;> simp [pays] <;> omega

theorem exchange (e a : Bool) :
    (if e then routing (if a then 1 else -1) else 1-routing (if a then 1 else -1)) =
      live 0.950 0.050 e (some a) := by
  cases e <;> cases a <;> norm_num [live,lottery.1,lottery.2]

theorem half :
    (0.819+0.737:ℝ)/2 = 0.778 ∧ (0.95+0.05:ℝ)/2 = 0.5 ∧
    (0.96+0.04:ℝ)/2 = 0.5 ∧
    0.001+0.5*0.778+0.5*0.819 = (0.7995:ℝ) ∧
    0.001+0.5*0.5+0.5*0.95 = (0.726:ℝ) ∧
    0.5*0.5+0.5*0.96 = (0.73:ℝ) ∧
    0.001+0.1*0.5+0.9*0.95 = (0.906:ℝ) ∧
    (0.906:ℝ) < 0.91 ∧ (0.79:ℝ) < 0.7995 ∧ (0.656784:ℝ) < 0.73 := by norm_num

def limit (S U V δ : ℝ) := 1-(S-U-δ)/(V-U)

theorem cuts :
    limit 0.790 0.778 0.819 0.001 = 30/41 ∧
    limit 0.910 0.500 0.950 0.001 = 41/450 ∧
    limit 0.656784 0.500 0.960 0 = 18951/28750 ∧
    30/41 ∈ Ioo (0.731705:ℝ) 0.731715 ∧
    41/450 ∈ Ioo (0.091105:ℝ) 0.091115 ∧
    18951/28750 ∈ Ioo (0.659165:ℝ) 0.659175 ∧
    0.2682 < (1:ℝ)-30/41 ∧ 0.9088 < (1:ℝ)-41/450 ∧ 0.3408 < (1:ℝ)-18951/28750 ∧
    limit (0.815*0.999-0.02) 0.778 0.819 0.001 < 30/41 ∧
    limit (0.95*0.998-0.02) 0.500 0.950 0.001 < 41/450 := by
  norm_num [limit]

end RenewableSelfRevision.Hardware.Interrupt
