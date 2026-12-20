import RenewableSelfRevision.HistoricalGradientAudit.Batch
import RenewableSelfRevision.HistoricalFormation.Windows

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Module
open scoped ENNReal NNReal RealInnerProductSpace
variable {Ω I D : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    [Fintype I] [Fintype D]
    {J : V D →L[ℝ] V I} {K : Ω → V D →L[ℝ] V I} {α ε δ r γ σ b h L B : ℝ} {n : ℕ}

theorem conditioningOnTrigger {s : Set Ω} (hs : MeasurableSet s) (hp : μ s ≠ 0) :
    μ[s | s] = 1 := by
  rw [cond_apply hs,inter_self,ENNReal.inv_mul_cancel hp (measure_ne_top μ _)]

theorem joint {U V : Set Ω} {P : Ω → Prop} {a c : ℝ} (hu : μ.real U ≤ a)
    (hv : μ.real V ≤ c) (h : ∀ ω, ω ∉ U → ω ∉ V → P ω) :
    Certified μ (a+c) P := by
  apply confidence
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le U V).trans (add_le_add hu hv))
  intro ω hω
  by_contra hb
  exact hω (h ω (fun hu => hb (Or.inl hu)) (fun hv => hb (Or.inr hv)))

variable [DecidableEq D] {J' : V D →L[ℝ] V I} {K' : Ω → V D →L[ℝ] V I}
    {α' ε' τ : ℝ}

theorem shared (h : μ.real (misses J K ε) ≤ α) (h' : μ.real (misses J' K' ε') ≤ α')
    (he : 0 ≤ ε) (he' : 0 ≤ ε') (hg : Gap J γ)
    (hd : δ = scale I D * ε) (ht : 2*δ < γ) :
    Certified μ (α+α') (fun ω => Ready J (K ω) δ δ ∧ ‖J'-K' ω‖ ≤ scale I D * ε') := by
  refine joint (coverage he h) (coverage he' h') ?_
  intro ω hu hv
  have hh : ‖J-K ω‖ ≤ δ := hd.symm ▸ le_of_not_gt hu
  exact ⟨⟨hh,learned hh hg le_rfl (by linarith)⟩,le_of_not_gt hv⟩

variable [DecidableEq I]

def changeSize (A B : V D →L[ℝ] V I) (i : I) := ‖row A i-row B i‖

def Correct (J J' K K' : V D →L[ℝ] V I) (τ r : ℝ) :=
  ∀ i, |changeSize K' K i - changeSize J' J i| ≤ 2*r ∧
    (row J' i = row J i → changeSize K' K i < τ) ∧
    (changeSize J' J i ≤ τ-2*r → changeSize K' K i ≤ τ) ∧
    (τ+2*r < changeSize J' J i → τ < changeSize K' K i)

theorem detected (h : μ.real (misses J K ε) ≤ α) (h' : μ.real (misses J' K' ε') ≤ α)
    (he : 0 ≤ max ε ε') (hr : r = √(Fintype.card D:ℝ)*max ε ε') (ht : 2*r < τ) :
    Certified μ (2*α) (fun ω => Correct J J' (K ω) (K' ω) τ r) := by
  rw [two_mul]
  refine joint h h' ?_
  intro ω hu hv i
  have ho : ‖row (K ω) i - row J i‖ ≤ r :=
    hr.symm ▸ rowRadius he (fun p => (passes hu p).trans (le_max_left _ _)) i
  have hn : ‖row (K' ω) i - row J' i‖ ≤ r :=
    hr.symm ▸ rowRadius he (fun p => (passes hv p).trans (le_max_right _ _)) i
  have hd := HistoricalFormation.discrepancy hn ho
  have hf := HistoricalFormation.flag hd ht
  exact ⟨hd,fun h => hf.1 (by rw [h,sub_self,norm_zero]),
    fun h => by unfold changeSize at h ⊢; linarith [(abs_le.mp hd).2],hf.2⟩

def update {C I : Type*} [DecidableEq C] (address : C) (flags : C → I → Bool)
    (test : I → Bool) (c : C) (i : I) :=
  if c=address ∧ test i=true then false else flags c i

theorem locality {C I : Type*} [DecidableEq C] (address : C) (flags : C → I → Bool)
    (test : I → Bool) (c : C) (i : I) :
    ((c ≠ address ∨ test i=false) → update address flags test c i = flags c i) ∧
    (test i=true → update address flags test address i = false) := by
  constructor
  · rintro (h|h) <;> simp [update,h]
  intro h; simp [update,h]

omit [DecidableEq D] [DecidableEq I] in
theorem releaseBudget {m e w spend overhead credit : ℝ} (release : I → Bool) (pay : I → ℝ)
    (hp : ∀ i, release i = true → pay i ≤ w)
    (hw : 0 ≤ w) (hs : spend ≤ overhead) (hc : 0 ≤ credit)
    (he : m+overhead+Fintype.card I*w < e) :
    m < e+credit-(spend+∑ i, if release i then pay i else 0) := by
  have h : (∑ i, if release i then pay i else 0) ≤ Fintype.card I*w := by
    calc
      _ ≤ ∑ _i : I, w := sum_le_sum fun i _ => by split <;> first | exact hp _ (by assumption) | exact hw
      _ = _ := by simp
  linarith

end RenewableSelfRevision.HistoricalGradientAudit
