import RenewableSelfRevision.HistoricalGradientAudit.Conditioning

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

def survived (enter : ℕ → Set Ω) (n : ℕ) := {ω | ∀ k ≤ n, ω ∈ enter k}

theorem exposures {enter : ℕ → Set Ω} (h0 : enter 0 = univ)
    (h : ∀ i, MeasurableSet[F i] (enter i)) : History F (survived enter) := by
  refine ⟨?_,?_,fun i j hij _ hω k hk => hω k (hk.trans hij)⟩
  · ext ω; simp [survived,h0]
  intro i
  have he : survived enter i = ⋂ k, ⋂ (_ : k ≤ i), enter k := by ext; simp [survived]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hki => F.mono hki _ (h k)

def operationRisk (μ : Measure Ω) (F : Filtration ℕ m) (enter : ℕ → Set Ω) (i : ℕ) :=
  μ[(enter (i+1))ᶜ.indicator (fun _ => (1:ℝ))|F i]

theorem survivalCondition {enter : ℕ → Set Ω} (h0 : enter 0 = univ)
    (h : ∀ i, MeasurableSet[F i] (enter i)) (i : ℕ) :
    hazard μ F (survived enter) i =ᵐ[μ.restrict (survived enter i)] operationRisk μ F enter i := by
  have he := exposures h0 h
  have hm := (F.le _ _ (h (i+1))).compl
  have hx : firstExit (survived enter) i = survived enter i ∩ (enter (i+1))ᶜ := by
    ext ω
    constructor
    · rintro ⟨hw,hn⟩
      refine ⟨hw,fun hj => hn ?_⟩
      intro k hk
      rcases (Nat.le_succ_iff.mp hk) with hl|rfl
      · exact hw _ hl
      exact hj
    exact fun hw => ⟨hw.1,fun hn => hw.2 (hn _ le_rfl)⟩
  have hi : (survived enter i ∩ (enter (i+1))ᶜ).indicator (fun _ => (1:ℝ)) =
      (survived enter i).indicator ((enter (i+1))ᶜ.indicator (fun _ => (1:ℝ))) := by
    funext ω
    by_cases hw : ω ∈ survived enter i
    · rw [Set.indicator_of_mem hw]
      by_cases hx : ω ∈ (enter (i+1))ᶜ
      · rw [Set.indicator_of_mem (Set.mem_inter hw hx),Set.indicator_of_mem hx]
      rw [Set.indicator_of_notMem (show ω ∉ survived enter i ∩ (enter (i+1))ᶜ from
        fun h => hx h.2),Set.indicator_of_notMem hx]
    rw [Set.indicator_of_notMem (show ω ∉ survived enter i ∩ (enter (i+1))ᶜ from
      fun h => hw h.1),Set.indicator_of_notMem hw]
  rw [hazard,hx,hi]
  have hu := condExp_indicator ((integrable_const (μ:=μ) (1:ℝ)).indicator hm) (he.past i)
  filter_upwards [ae_restrict_mem (μ:=μ) (he.observed i),ae_restrict_of_ae hu] with ω hw hω
  exact hω.trans (Set.indicator_of_mem hw _)

variable {C : Type*} [Fintype C]

structure Certificate (w p q r s ε b d : C → ℝ) (α y : ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  deployedRisk : y = ∑ x, w x*s x
  includes : ∀ x, 0 < w x →
    |p x-q x| ≤ ε x ∧ |r x-p x| ≤ b x ∧ |s x-q x| ≤ d x ∧ r x+ε x+b x+d x ≤ α

theorem Certificate.risk {w p q r s ε b d : C → ℝ} {α y : ℝ}
    (h : Certificate w p q r s ε b d α y) : y ≤ α := by
  calc
    _ = ∑ x, w x*s x := h.deployedRisk
    _ ≤ ∑ x, w x*α := by
      apply sum_le_sum
      intro x _
      rcases (h.nonnegative x).eq_or_lt with hz|hp
      · simp [← hz]
      have ht := h.includes x hp
      exact mul_le_mul_of_nonneg_left
        (HistoricalFormation.transfer ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).2 hp.le
    _ = _ := by rw [← sum_mul,h.total,one_mul]

theorem interface {enter : ℕ → Set Ω}
    {w p q r s ε b d : ℕ → Ω → C → ℝ}
    (h0 : enter 0 = univ) (h : ∀ i, MeasurableSet[F i] (enter i))
    (hc : ∀ i, ∀ᵐ ω ∂μ.restrict (survived enter i),
      Certificate (w i ω) (p i ω) (q i ω) (r i ω) (s i ω)
        (ε i ω) (b i ω) (d i ω) (a i) (operationRisk μ F enter i ω))
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ n, ∑ i ∈ range n, a i ≤ β) :
    max (max 0 (1-β)) (⨅ n, product a n) ≤ μ.real (⋂ n, enter n) := by
  have he := exposures h0 h
  have hh : Bounded μ F (survived enter) a := by
    intro i
    filter_upwards [hc i,survivalCondition (μ:=μ) h0 h i] with ω hw hω
    exact hω.trans_le hw.risk
  have eq : (⋂ n, enter n) = ⋂ n, survived enter n := by
    ext ω
    constructor
    · exact fun h => Set.mem_iInter.mpr fun _ k _ => Set.mem_iInter.mp h k
    exact fun h => Set.mem_iInter.mpr fun k => Set.mem_iInter.mp h k k le_rfl
  rw [eq]
  exact max_le (he.allocated hh (fun i => (ha i).1) hs) (he.infinite hh ha)

end RenewableSelfRevision.HistoricalGradientAudit
