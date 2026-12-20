import RenewableSelfRevision.TraceWalk.Cut
import RenewableSelfRevision.TraceOperator.Mass
import RenewableSelfRevision.TraceOperator.Power

/-! Exact two-sided finite-walk identity under Lebesgue preparation. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open MeasureTheory TraceOperator Energy
open scoped RealInnerProductSpace
variable {G B} {γ : ℝ} (hg : Joint.Geometry G γ) (hb : 0 < B)
  (hv : ∀ i, 0 < v i) (i : ι) (ε : ℝ) (n k : ℕ)

def band (i : ι) (ε : ℝ) := {x : ι → ℝ | x i < ε}

omit [Fintype ι] in
theorem band_meas : MeasurableSet (band i ε) :=
  measurableSet_lt (measurable_pi_apply i) measurable_const

abbrev unitOrbit :=
  ((step v 0 hg.compact.measurableSet B)^n) (ground v 0 hg.compact)

include hb in
theorem orbit_ae :
    ⇑(unitOrbit v (B:=B) hg n) =ᵐ[volume] mass v 0 G B n := by
  simpa [weight] using mass_power v 0 hg.compact hb (fun x hx => hg.nn x hx) n

abbrev twoSided :=
  ((step v 0 hg.compact.measurableSet B)^n) (mask (band_meas i ε) (unitOrbit v (B:=B) hg k))

include hb in
theorem via_ae :
    ⇑(twoSided v (B:=B) hg i ε n k) =ᵐ[volume] via v G B hv i ε n k := by
  induction n with
  | zero =>
    rw [twoSided,pow_zero,ContinuousLinearMap.one_apply]
    filter_upwards [mask_ae (band_meas i ε) (unitOrbit v (B:=B) hg k),orbit_ae v hg hb k]
      with x h1 h2
    rw [h1,via_zero]
    by_cases h : x i < ε <;> simp [band,h,h2]
  | succ n ih =>
    have hh := ae_step v 0 hg.compact.measurableSet hb (fun x hx => hg.nn x hx)
      (via v G B hv i ε n k) (fun x => via_out v G B hv i ε n k x)
      (f:=twoSided v (B:=B) hg i ε n k) (by simpa [weight] using ih)
    rw [twoSided,pow_succ',ContinuousLinearMap.mul_apply]
    have ht (a : Step ι) : tilt v 0 B a = 1 := by
      rcases a with _|⟨j,_|_⟩ <;> simp [tilt]
    filter_upwards [hh] with x hx
    simpa [weight,ht,twoSided,via_step] using hx

include hg hb in
theorem reversible :
    (∫ x in G, via v G B hv i ε n n x) =
      ∫ x in G ∩ band i ε, mass v 0 G B n x ^2 := by
  have hh : (∫ x in G, via v G B hv i ε n n x) =
      ⟪twoSided v (B:=B) hg i ε n n,ground v 0 hg.compact⟫ := by
    rw [inner_eq,← integral_indicator hg.compact.measurableSet]
    apply integral_congr_ae
    filter_upwards [via_ae v hg hb hv i ε n n,ground_ae v 0 hg.compact] with x hx h1
    rw [hx,h1]
    by_cases h : x ∈ G <;> simp [h,weight]
  rw [hh,twoSided,symmetric_power _ (symmetric_step _ _ _ _),inner_eq,
    ← integral_indicator (hg.compact.measurableSet.inter (band_meas i ε))]
  apply integral_congr_ae
  filter_upwards [mask_ae (band_meas i ε) (unitOrbit v (B:=B) hg n),orbit_ae v hg hb n] with x hx h1
  change _ * unitOrbit v (B:=B) hg n x = _
  rw [hx,h1]
  by_cases h : x ∈ G
  · by_cases hi : x ∈ band i ε <;> simp [hi,h,h1,sq]
  · simp [h,mass_out _ _ _ _ h]



end RenewableSelfRevision.TraceWalk
