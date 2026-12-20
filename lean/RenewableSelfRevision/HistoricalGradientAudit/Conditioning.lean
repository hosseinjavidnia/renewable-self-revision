import RenewableSelfRevision.HistoricalGradientAudit.Batch
import RenewableSelfRevision.HistoricalFormation.Decision

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

structure History (F : Filtration ℕ m) (S : ℕ → Set Ω) : Prop where
  start : S 0 = univ
  past : ∀ i, MeasurableSet[F i] (S i)
  nested : Antitone S

def firstExit (S : ℕ → Set Ω) (i : ℕ) := S i \ S (i+1)

def hazard (μ : Measure Ω) (F : Filtration ℕ m) (S : ℕ → Set Ω) (i : ℕ) :=
  μ[(firstExit S i).indicator (fun _ => (1:ℝ))|F i]

theorem History.observed (h : History F S) (i : ℕ) : MeasurableSet (S i) :=
  F.le i _ (h.past i)

theorem History.exits (h : History F S) (i : ℕ) : MeasurableSet (firstExit S i) :=
  (h.observed _).diff (h.observed _)

theorem History.disjoint (h : History F S) :
    Pairwise (Function.onFun Disjoint (firstExit S)) := by
  have aux {i j : ℕ} (hij : i < j) : Disjoint (firstExit S i) (firstExit S j) := by
    exact Set.disjoint_left.mpr fun _ hi hj => hi.2 (h.nested hij hj.1)
  exact fun _ _ he => (lt_or_gt_of_ne he).elim aux (fun h => (aux h).symm)

theorem History.complement (h : History F S) : (⋂ n, S n) = (⋃ n, firstExit S n)ᶜ := by
  ext ω
  constructor
  · intro hx hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    exact hi.2 (Set.mem_iInter.mp hx _)
  intro hu
  apply Set.mem_iInter.mpr
  intro i
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    by_contra hb
    exact hu (Set.mem_iUnion.mpr ⟨i,ih,hb⟩)

theorem History.limit (h : History F S) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real (⋂ n, S n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (h.observed i).nullMeasurableSet)
      h.nested ⟨0,measure_ne_top μ _⟩)

theorem History.debit (h : History F S) {i : ℕ} {u : Ω → ℝ}
    (hu : IntegrableOn u (S i) μ)
    (hh : ∀ᵐ ω ∂μ.restrict (S i), hazard μ F S i ω ≤ u ω) :
    μ.real (firstExit S i) ≤ ∫ ω in S i, u ω ∂μ := by
  have he := integral_mono_ae integrable_condExp.integrableOn hu hh
  have hs : S i ∩ firstExit S i = firstExit S i := inter_eq_self_of_subset_right (fun _ h => h.1)
  rw [setIntegral_condExp (F.le i) ((integrable_const _).indicator (h.exits i)) (h.past i),
      setIntegral_indicator (h.exits i),hs,setIntegral_const,smul_eq_mul,mul_one] at he
  exact he

def Bounded (μ : Measure Ω) (F : Filtration ℕ m) (S : ℕ → Set Ω) (a : ℕ → ℝ) :=
  ∀ i, ∀ᵐ ω ∂μ.restrict (S i), hazard μ F S i ω ≤ a i

omit [IsProbabilityMeasure μ] in
theorem deployed (p q r ε b d : ℕ → Ω → ℝ)
    (h : ∀ i, ∀ᵐ ω ∂μ.restrict (S i),
      |p i ω - q i ω| ≤ ε i ω ∧ |r i ω-p i ω| ≤ b i ω ∧
      |hazard μ F S i ω-q i ω| ≤ d i ω ∧ r i ω+ε i ω+b i ω+d i ω ≤ a i) :
    Bounded μ F S a := by
  intro i
  filter_upwards [h i] with ω hw
  exact (HistoricalFormation.transfer hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2

theorem History.bound (h : History F S) (hh : Bounded μ F S a) (i : ℕ) :
    μ.real (firstExit S i) ≤ a i * μ.real (S i) := by
  have he := h.debit (u:=fun _ => a i) (integrable_const _).integrableOn (hh i)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at he
  exact he

def product (a : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, (1-a i)

theorem History.finite (h : History F S) (hh : Bounded μ F S a)
    (ha : ∀ i, a i ≤ 1) (n : ℕ) :
    product a n ≤ μ.real (S n) := by
  apply HistoricalFormation.survival (s:=fun n => μ.real (S n)) (by simp [h.start]) ha _ n
  intro i
  have he := h.bound hh i
  rw [firstExit,measureReal_diff (h.nested (Nat.le_succ i)) (h.observed _)] at he
  exact he

theorem productLimit (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) :
    Tendsto (product a) atTop (𝓝 (⨅ n, product a n)) := by
  have hp (n : ℕ) : 0 ≤ product a n :=
    prod_nonneg fun i _ => sub_nonneg.mpr (ha i).2
  apply tendsto_atTop_ciInf _ ⟨0,by rintro _ ⟨n,rfl⟩; exact hp n⟩
  apply antitone_nat_of_succ_le
  intro i
  rw [product,prod_range_succ]
  exact mul_le_of_le_one_right (hp i) (sub_le_self _ (ha i).1)

theorem History.infinite (h : History F S) (hh : Bounded μ F S a)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) :
    (⨅ n, product a n) ≤ μ.real (⋂ n, S n) :=
  le_of_tendsto_of_tendsto (productLimit ha) (h.limit μ)
    (Eventually.of_forall (h.finite hh (fun i => (ha i).2)))

theorem History.expected (h : History F S) {u : ℕ → Ω → ℝ}
    (hu : ∀ i, IntegrableOn (u i) (S i) μ)
    (hh : ∀ i, ∀ᵐ ω ∂μ.restrict (S i), hazard μ F S i ω ≤ u i ω)
    (hs : ∀ n, ∑ i ∈ range n, (∫ ω in S i, u i ω ∂μ) ≤ β) :
    max 0 (1-β) ≤ μ.real (⋂ n, S n) := by
  rw [h.complement]
  exact HistoricalFormation.neverExit h.exits (fun i => h.debit (hu i) (hh i)) hs

theorem History.allocated (h : History F S) (hh : Bounded μ F S a)
    (ha : ∀ i, 0 ≤ a i) (hs : ∀ n, ∑ i ∈ range n, a i ≤ β) :
    max 0 (1-β) ≤ μ.real (⋂ n, S n) := by
  rw [h.complement]
  apply HistoricalFormation.neverExit h.exits _ hs
  intro i
  exact (h.bound hh i).trans (mul_le_of_le_one_right (ha i) (by
    simpa using measureReal_mono (μ:=μ) (Set.subset_univ (S i))))

theorem History.zero (h : History F S) (hh : Bounded μ F S (fun _ => 0)) :
    μ.real (⋂ n, S n) = 1 := by
  have hl := h.allocated hh (by simp) (β:=0) (by simp)
  have hu := measureReal_mono (μ:=μ) (Set.subset_univ (⋂ n, S n))
  simp at hl hu
  exact le_antisymm hu hl

end RenewableSelfRevision.HistoricalGradientAudit
