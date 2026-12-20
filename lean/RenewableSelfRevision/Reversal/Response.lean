import RenewableSelfRevision.Reversal.Direction

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Perron Perron.Block Sensitivity
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

structure Series (P : ℝ → Block S A) (J : S → A → ℝ) : Prop extends Fixed P where
  reciprocal : ∀ᶠ a in 𝓝 0, Nonempty (Reciprocal (P a) J a)

def current (P : ℝ → Block S A) (J : S → A → ℝ) (o : S) (a : ℝ) :=
  (P a).localMean J o

def variance (P : ℝ → Block S A) (J : S → A → ℝ) (o : S) (a : ℝ) :=
  covariance J J o (P a).eigen.law

variable {P : ℝ → Block S A} {J : S → A → ℝ} (o : S)

theorem slice (k : ℝ) :
    HasDerivAt (fun a : ℝ => (a,k*a)) (1,k) 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).const_mul k)

namespace Series
variable (h : Series P J)
include h

theorem middle_zero :
    (fun a : ℝ => direction (pressure P J) (a,(-1/2)*a)) =ᶠ[𝓝 0] fun _ => 0 := by
  have he : ContinuousAt (fun a : ℝ => (a,(-1/2)*a)) 0 := (slice _).continuousAt
  have ha := h.analytic_joint J
  let o := Classical.arbitrary S
  rw [show (0:Plane) = ((0:ℝ),(-1/2)*(0:ℝ)) by ext <;> simp] at ha
  filter_upwards [h.reciprocal,he.eventually ha.eventually_analyticAt] with a hr ht
  obtain ⟨r⟩ := hr
  rw [first J o ht]
  change ((P a).tilt J ((-1/2)*a)).localMean J o = 0
  rw [show (-1/2)*a = -a/2 by ring]
  exact middle o r

theorem equilibrium : current P J o 0 = 0 := by
  obtain ⟨r⟩ := h.reciprocal.self_of_nhds
  simpa [current] using middle o r

omit h in
theorem tilt_variance (a : ℝ) :
    covariance J J o ((P a).tilt J 0).eigen.law = variance P J o a :=
  congrArg (fun M : Block S A => covariance J J o M.eigen.law) ((P a).tilt_zero J)

theorem regular : AnalyticAt ℝ (current P J o) 0 ∧ AnalyticAt ℝ (variance P J o) 0 := by
  let f := pressure P J
  have he : AnalyticAt ℝ (fun a : ℝ => (a,(0:ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have ha := h.analytic_joint J
  have hf := direction_analytic ha
  have hg := direction_analytic hf
  have ht := he.continuousAt.eventually ha.eventually_analyticAt
  constructor
  · refine (hf.comp' (f := fun a : ℝ => (a,(0:ℝ))) (x := 0) he).congr ?_
    filter_upwards [ht] with a hx
    simpa [current] using first J o hx
  · refine (hg.comp' (f := fun a : ℝ => (a,(0:ℝ))) (x := 0) he).congr ?_
    filter_upwards [ht] with a hx
    exact (second J o hx).trans (tilt_variance o a)

theorem response : HasDerivAt (current P J o) (variance P J o 0 / 2) 0 := by
  let f := direction (pressure P J)
  let D := fderiv ℝ f 0
  have ha := h.analytic_joint J
  have hf : HasFDerivAt f D 0 := (direction_analytic ha).hasStrictFDerivAt.hasFDerivAt
  have ht : D (1,-1/2) = 0 := by
    have hu : HasFDerivAt f D ((0:ℝ),(-1/2)*(0:ℝ)) := by simpa using hf
    exact (HasFDerivAt.comp_hasDerivAt 0 (f := fun a : ℝ => (a,(-1/2)*a)) hu (slice (-1/2))).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq h.middle_zero)
  have hv : D (0,1) = variance P J o 0 := by
    exact (second J o ha).trans (tilt_variance o 0)
  have hw : D (1,0) = variance P J o 0 / 2 := by
    rw [show ((1,0):Plane) = (1,-1/2) + (1/2 : ℝ) • ((0,1):Plane) by
      ext <;> norm_num,map_add,map_smul,ht,hv,smul_eq_mul]
    ring
  have hh : HasDerivAt (fun a : ℝ => (a,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  rw [← hw]
  refine (HasFDerivAt.comp_hasDerivAt 0 (f := fun a : ℝ => (a,(0:ℝ))) hf hh).congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt.eventually ha.eventually_analyticAt] with a hx
  simpa [current,f] using (first J o hx).symm

end Series
end RenewableSelfRevision.Reversal
