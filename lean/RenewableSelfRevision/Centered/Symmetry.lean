import RenewableSelfRevision.Centered.Midpoint

/-! Symmetry in a box of forced lines. The center achieves at least the
unpriced optimum for every terminal price, in any covariance rank. -/
noncomputable section
namespace RenewableSelfRevision.Centered
open Filter Set MeasureTheory Wiener Coefficient LogConcave Service
open scoped NNReal Topology Classical
variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T ε : ℝ} {x y : I → ℝ}

def flip (x : I → ℝ) (i : I) := 1-x i
def middle (I : Type*) (_ : I) := (1:ℝ)/2

variable [IsEmpty F]

omit [Fintype F] [Fintype I] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] in
theorem opposite (w : C(ℝ≥0,E)) :
    -w ∈ continuousEvent (uses R) (box _) T (flip x) ↔
      w ∈ continuousEvent (uses R) (box _) T x := by
  have he (t : ℝ) (i : I ⊕ F) :
      mixedPath (flip x) (uses R (-w)) t i = 1 - mixedPath x (uses R w) t i := by
    rcases i with i|i
    · simp [mixedPath,flip,uses]; ring
    · exact isEmptyElim i
  constructor <;> intro h t ht
  · have hh := h t ht
    constructor <;> intro i
    · have h' := hh.2 i
      rw [he] at h'
      change _ ≤ (1:ℝ) at h'
      change (0:ℝ) ≤ _
      linarith
    · have h' := hh.1 i
      rw [he] at h'
      change (0:ℝ) ≤ _ at h'
      change _ ≤ (1:ℝ)
      linarith
  · have hh := h t ht
    constructor <;> intro i <;> rw [he]
    · exact sub_nonneg.mpr (hh.2 i)
    · exact sub_le_self _ (hh.1 i)

omit [Fintype F] [Fintype I] [IsEmpty F] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem unpriced (T : ℝ) (x : I → ℝ) :
    sectionMass R 0 L (box _) T x =
      (law L).real (continuousEvent (uses R) (box _) T x) := by
  have hb := box_geometry (κ:=I ⊕ F)
  have hm := sectionEvent_measurable R hb.down hb.nn hb.compact.isClosed T x
  simp only [sectionMass,mark,ContinuousLinearMap.zero_apply,Real.exp_zero,
    integral_indicator_const _ hm,smul_eq_mul,mul_one]

omit [Fintype F] [Fintype I] in
theorem reflected_mass (T : ℝ) (x : I → ℝ) :
    sectionMass R 0 L (box _) T x = sectionMass R 0 L (box _) T (flip x) := by
  have hb := box_geometry (κ:=I ⊕ F)
  have hm := sectionEvent_measurable R hb.down hb.nn hb.compact.isClosed T (flip x)
  rw [unpriced,unpriced,← (wiener_neg L).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext w
  exact (opposite R w).symm

theorem maximal (hT : 0 ≤ T) :
    sectionSup R 0 L (box _) T ≤ sectionMass R Z L (box _) T (middle I) := by
  have hb := box_geometry (κ:=I ⊕ F)
  have hm := sectionEvent_measurable R hb.down hb.nn hb.compact.isClosed T (middle I)
  have hs : ∀ w, -w ∈ continuousEvent (uses R) (box _) T (middle I) ↔
      w ∈ continuousEvent (uses R) (box _) T (middle I) := by
    have he : flip (middle I) = middle I := by ext; simp [middle,flip]; norm_num
    intro w
    simpa only [he] using opposite R (x:=middle I) (T:=T) w
  refine ciSup_le fun x => ?_
  have h := center_closed R 0 L hT hb.convex hb.down hb.nn hb.compact.isClosed
    ⟨le_rfl,fun _ => zero_le_one⟩ (reflected_mass R L T x)
  have he : mid x (flip x) = middle I := by
    ext i
    simp [mid,flip,middle]
    ring
  rw [he,unpriced R L T (middle I)] at h
  exact h.trans (symmetric_event_le Z L hm hs T)

end RenewableSelfRevision.Centered
