import RenewableSelfRevision.Verified.Heat.SegmentEigen
import RenewableSelfRevision.Verified.Heat.Smoothing
import RenewableSelfRevision.Verified.Heat.Source

/-! Classical heat equation and reflecting boundary at positive times.
The extension at negative times agrees with time zero. -/
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real

variable {L D t : ℝ} (h : 0 < L) (hd : 0 < D) (f : Data L)

def lifted (hl : 0 < L) (hp : 0 < D) (g : Data L) (t x : ℝ) :=
  (intervalHeat hl hp).T t g (fold hl x)

theorem lifted_eq (ht : 0 < t) :
    lifted h hd f t = convolution h f (2*D*t) := by
  ext x
  rw [lifted,formula,conv_eq h f (by positivity)]
  exact average_scale h _ _ x

theorem boundary_symmetric (t a : ℝ) (ha : a = 0 ∨ a = L) (x : ℝ) :
    lifted h hd f t (2*a-x) = lifted h hd f t x := by
  unfold lifted
  rcases ha with rfl|rfl
  · rw [mul_zero,zero_sub,fold_neg]
  · rw [show 2*a-x = -x+2*a by ring,fold_period,fold_neg]

theorem endpoint (ht : 0 < t) (a : ℝ) (ha : a = 0 ∨ a = L) :
    HasDerivAt (lifted h hd f t) 0 a := by
  have H : DifferentiableAt ℝ (lifted h hd f t) a := by
    rw [lifted_eq h hd f ht]
    exact (diff_x h f (by positivity) a).2.differentiableAt
  have H' := H.hasDerivAt
  have K : HasDerivAt (lifted h hd f t) (deriv (lifted h hd f t) a) (2*a-a) := by
    rwa [show 2*a-a=a by ring]
  have F := K.scomp (h:=fun x => 2*a-x) a ((hasDerivAt_id' a).const_sub (2*a))
  have he : lifted h hd f t ∘ (fun x => 2*a-x) = lifted h hd f t :=
    funext (boundary_symmetric h hd f t a ha)
  rw [he,smul_eq_mul] at F
  have hz : deriv (lifted h hd f t) a = 0 := by linarith [F.unique H']
  rwa [hz] at H'

theorem classical (ht : 0 < t) (x : ℝ) :
    DifferentiableAt ℝ (lifted h hd f t) x ∧
    DifferentiableAt ℝ (deriv (lifted h hd f t)) x ∧
    HasDerivAt (fun s => lifted h hd f s x)
      (D * deriv (deriv (lifted h hd f t)) x) t := by
  have hv : 0 < 2*D*t := by positivity
  rw [lifted_eq h hd f ht]
  refine ⟨(diff_x h f hv x).2.differentiableAt,(diff_xx h f hv x).differentiableAt,?_⟩
  have H := (diff_v h f hv x).scomp (h:=fun s => 2*D*s) t
    ((hasDerivAt_id' t).const_mul (2*D))
  rw [smul_eq_mul,mul_one,show ∀ z : ℝ, (2*D)*(2⁻¹*z) = D*z by intro; ring] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact congrFun (lifted_eq h hd f hs) x

theorem reflected (ht : 0 < t) :
    (∀ x : Segment L, lifted h hd f t x = (intervalHeat h hd).T t f x) ∧
    HasDerivAt (lifted h hd f t) 0 0 ∧ HasDerivAt (lifted h hd f t) 0 L ∧
    ∀ x : ℝ, HasDerivAt (fun s => lifted h hd f s x)
       (D * deriv (deriv (lifted h hd f t)) x) t :=
  ⟨fun x => by simp [lifted],endpoint h hd f ht 0 (.inl rfl),
    endpoint h hd f ht L (.inr rfl),fun x => (classical h hd f ht x).2.2⟩

end RenewableSelfRevision.Neumann

