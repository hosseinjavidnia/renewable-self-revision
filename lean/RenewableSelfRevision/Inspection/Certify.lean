import RenewableSelfRevision.Response.Transaction
import RenewableSelfRevision.Response.Confidence
import RenewableSelfRevision.Learning.Selection

noncomputable section
namespace RenewableSelfRevision.Inspection
open RenewableSelfRevision.Learning RenewableSelfRevision.Response RenewableSelfRevision.Predictor
open MeasureTheory ProbabilityTheory Filter Set Real Topology

/-- A nonzero comparator can project to zero. This case has zero gain in
the frozen base, but its eventual debit and deployment still need charging. -/
theorem gain_all {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A P : E →L[ℝ] E} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ v, P (A v) = P v) {loss : E → ℝ} {x g : E} {l α t : ℝ}
    (hα : 0 < α) (hl : α*l ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hD : 0 < loss x - loss (x+(-α) • A g))
    (hc : lossControl loss x g l ((-α) • A g))
    (hv : lossControl loss x g l (t • P ((-α) • A g))) :
    A g ≠ 0 ∧ t*fraction A P g/3 ≤
    (loss x-loss (x+t • P ((-α) • A g)))/(loss x-loss (x+(-α) • A g)) := by
  constructor
  · intro h
    simp [h] at hD
  by_cases hp : P g = 0
  · simp [fraction,hPA,hp]
  have hh := persistent_gain hA hP hPA hα hl ht le_rfl hD hp hc hv
  exact hh.2.1.trans hh.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- At deterministic exposure the zero-count selection is possible and
has conditional error one. The counter need only distinguish zero from positive. -/
theorem zero_only {h t a : ℝ} (X : Count μ (h*t)) (hl : exp (-(h*t)) ≤ a/2) :
    (cond μ {ω | X.n ω = 0}).real {ω | h ∉ rates t a (X.n ω)} = 1 := by
  have hh := discarded X hl
  exact conditional_failure (X.measurable (measurableSet_singleton 0)) hh.1
    (fun ω hw => hh.2 ω hw)

def boundedRead (N n : ℕ) : Fin (N+1) := ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def goodRead (N n : ℕ) (k t a : ℝ) :=
  (boundedRead N n).val < N ∧ k ∈ rates t a (boundedRead N n).val

theorem single_failure {h t a : ℝ} (X : Count μ (h*t)) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (N : ℕ) :
    μ.real {ω | ¬goodRead N (X.n ω) h t a} ≤ a + tail (h*t) N := by
  have hu : μ.real {ω | N ≤ X.n ω} = tail (h*t) N := X.upper N
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (exact_coverage X hh ha) hu.le))
  intro ω hω
  by_cases h : X.n ω < N
  · left
    intro he
    exact hω (by simp [goodRead,boundedRead,h,min_eq_left h.le,he])
  exact Or.inr (le_of_not_gt h)

/-- No independence between the two counters, funding or physical survival.
N is a wall state for overflow. Its value never enables certification. -/
theorem finite_shield {k K τ H a : ℝ} (hk : 0 ≤ k) (hK : k < K)
    (hτ : 0 ≤ τ) (hH : τ < H) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (X : Count μ (k*t)) (Y : Count μ (K*t))
        (A : Set Ω),
      max 0 (μ.real A - 4*a) ≤ μ.real {ω | ω ∈ A ∧
        goodRead N (X.n ω) k t a ∧ goodRead N (Y.n ω) K t a ∧
        sSup (rates t a (boundedRead N (Y.n ω)).val)*τ +
          sSup (rates t a (boundedRead N (X.n ω)).val)*(H-τ) <
            sInf (rates t a (boundedRead N (Y.n ω)).val)*H} := by
  filter_upwards [shrink_gate hK hτ hH ha] with t hs
  filter_upwards [(tail_limit (k*t)).eventually (gt_mem_nhds ha),
    (tail_limit (K*t)).eventually (gt_mem_nhds ha)] with N hu hv
  intro X Y A
  have he := (measureReal_union_le _ _).trans (add_le_add
    (single_failure X hk ha.le N) (single_failure Y (hk.trans hK.le) ha.le N))
  have hb := he.trans (show a + tail (k*t) N + (a + tail (K*t) N) ≤ 4*a by
    change tail (k*t) N < a at hu
    change tail (K*t) N < a at hv
    linarith)
  apply first_passage hb
  intro ω hm hh
  have hx : goodRead N (X.n ω) k t a := by_contra (fun he => hh (Or.inl he))
  have hy : goodRead N (Y.n ω) K t a := by_contra (fun he => hh (Or.inr he))
  exact ⟨hm,hx,hy,hs _ _ hx.2 hy.2⟩

end RenewableSelfRevision.Inspection
