import RenewableSelfRevision.HistoricalSignalAudit.Occurrence
import RenewableSelfRevision.HistoricalSignalAudit.Shared
import RenewableSelfRevision.HistoricalInformation.Charts
import RenewableSelfRevision.HistoricalInformation.Forecast

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Anchors
open HistoricalInformation ProbabilityTheory MeasureTheory Relation Set
open scoped Classical ENNReal ProbabilityTheory
variable {X : Type*} {w : X → X → Set ℝ} {a : X → Bool} {A : Set X}

/-- Consistency of a labelled subset is also sufficient for an extension. -/
theorem extend_iff (hw : ∀ x y, w x y ⊆ Icc (0:ℝ) 2) :
    (∃ v, BridgeLaw w v ∧ EqOn v a A) ↔
      ∀ x ∈ A,∀ y ∈ A,EqvGen (Edge w) x y → a x = a y := by
  constructor
  · rintro ⟨v,hv,he⟩ x hx y hy h
    exact (he hx).symm.trans ((along ((graph hw).mp hv) h).trans (he hy))
  intro h
  let R := EqvGen (Edge w)
  let v (x) := decide (∃ y ∈ A,R x y ∧ a y=true)
  refine ⟨v,(graph hw).mpr ?_,?_⟩
  · intro x y he
    have hh : R x y := EqvGen.rel _ _ he
    unfold v
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨z,hz,hr,ha⟩ => ⟨z,hz,EqvGen.trans _ _ _ (EqvGen.symm _ _ hh) hr,ha⟩,
      fun ⟨z,hz,hr,ha⟩ => ⟨z,hz,EqvGen.trans _ _ _ hh hr,ha⟩⟩
  intro x hx
  by_cases ha : a x=true
  · rw [ha]
    exact decide_eq_true ⟨x,hx,EqvGen.refl _,ha⟩
  have hh : ¬∃ y ∈ A,R x y ∧ a y=true := by
    rintro ⟨y,hy,hr,hv⟩
    exact ha ((h x hx y hy hr).trans hv)
  exact (decide_eq_false hh).trans (Bool.eq_false_iff.mpr ha).symm

theorem identity {l u b : X → Prop} (hyp : ∀ x, b x ↔ l x ∧ u x) (x : X) :
    (l x → u x → b x) ∧ (¬u x → ¬b x) :=
  ⟨fun hl hu => (hyp x).mpr ⟨hl,hu⟩,fun hn hb => hn ((hyp x).mp hb).2⟩

theorem felt {P : Type*} [Nonempty P] {H : ℕ} (f g : P → ℕ → ℝ)
    {r e₁ e₂ : ℝ} (hf : ∀ p i, i < H → f p i ≤ g p i) (hg : ∀ p i,i < H → g p i ≤ 1)
    (bridge : (⨆ p,∑ i ∈ Finset.range H,f p i)-r ≤
      (⨆ p,∑ i ∈ Finset.range H,g p i)-r → e₁ ≤ e₂) :
    e₁ ≤ e₂ := bridge (sub_le_sub_right (ordering f g hf hg) r)

theorem sideChannel {t : ℝ} (ht : 0 < t) :
    tv (Measure.dirac t) (Measure.dirac (0:ℝ))=1 := by
  apply separated (S:={t}) (measurableSet_singleton _)
  · simp [measureReal_def]
  simp [measureReal_def,ht.ne]

theorem sampling :
    ((1:ℝ)/2*1+1/2*(1/2))=3/4 ∧
    ((1:ℝ)/2*1)/(1/2*1+1/2*(1/2))=2/3 ∧ (2:ℝ)/3<3/4 := by norm_num

theorem rewriteLoss :
    (∫ _ : Unit,(0:ℝ) ∂Measure.dirac ()) < (1:ℝ) := by simp

end RenewableSelfRevision.HistoricalSignalAudit.Anchors
