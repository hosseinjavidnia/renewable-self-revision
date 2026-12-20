import RenewableSelfRevision.Placement.Ray
import RenewableSelfRevision.Ground.Unique
import RenewableSelfRevision.Trace.Ground

/-! A smooth mode on the region with reflection on the lower faces and
zero amplitude at the upper end of each nonempty coordinate section. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Set MeasureTheory Filter Energy TraceFace
open scoped Classical RealInnerProductSpace ContDiff

variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)} {γ : ℝ} {v : ι → ℝ} {b : ℝ}

structure Wave (G : Set (ι → ℝ)) (v : ι → ℝ) (b : ℝ) where
  w : (ι → ℝ) → ℝ
  d : ι → (ι → ℝ) → ℝ
  k : ι → (ι → ℝ) → ℝ
  wc : Continuous w
  dc : ∀ i, Continuous (d i)
  kc : ∀ i, Continuous (k i)
  wd : ∀ i y r, HasDerivAt (fun s => w (put i y s)) (d i (put i y r)) r
  dk : ∀ i y r, HasDerivAt (fun s => d i (put i y s)) (k i (put i y r)) r
  lower : ∀ i y, d i (put i y 0) = 0
  upper : ∀ i y, (∀ r, put i y r ∉ G) ∨ ∃ a : ℝ, 0 ≤ a ∧
    (∀ r, put i y r ∈ G ↔ r ∈ Icc 0 a) ∧ w (put i y a) = 0
  nonnegative : ∀ x ∈ G, 0 ≤ w x
  unit : (∫ x in G, w x ^ 2) = 1
  eigen : ∀ x ∈ G, (∑ i, v i/2 * k i x) = -b * w x

theorem put_deriv (i : ι) (y : Plane i) (r : ℝ) :
    HasDerivAt (put i y) (Pi.single i 1) r := by
  have he : put i y = fun s => put i y 0 + s • (Pi.single i (1:ℝ) : ι → ℝ) := by
    funext s
    have hh : s • (Pi.single i (1:ℝ) : ι → ℝ) = Pi.single i s := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      simp [Pi.single_eq_of_ne hj]
    rw [hh,put_add,zero_add]
  rw [he]
  simpa only [one_smul] using (((hasDerivAt_id' r).smul_const
    (Pi.single i (1:ℝ) : ι → ℝ)).const_add (put i y 0))

theorem put_cont (i : ι) (y : Plane i) : Continuous (put i y) :=
  continuous_iff_continuousAt.mpr fun r => (put_deriv i y r).continuousAt

namespace Wave
variable (W : Wave G v b) (i : ι) (hg : Joint.Geometry G γ)

theorem exit_cont (y : Plane i) :
    ContinuousOn (fun r => G.indicator W.w (put i y r)) (Ici 0) := by
  rcases W.upper i y with h|⟨a,ha,hm,hz⟩
  · simp only [indicator_of_notMem (h _)]
    exact continuousOn_const
  refine ((W.wc.comp (put_cont i y)).comp
    (continuous_id.min (continuous_const (y:=a)))).continuousOn.congr ?_
  intro r hr
  dsimp only
  rcases le_total r a with h|h
  · rw [indicator_of_mem ((hm r).mpr ⟨hr,h⟩)]
    simp [min_eq_left h]
  simp only [Function.comp_apply,id,min_eq_right h,hz]
  by_cases hx : put i y r ∈ G
  · rw [indicator_of_mem hx,le_antisymm ((hm r).mp hx).2 h,hz]
  exact indicator_of_notMem hx _

theorem pair_zero {φ : (ι → ℝ) → ℝ} (h : Test φ) (y : Plane i) :
    (∫ r, φ (put i y r) * G.indicator (W.d i) (put i y r)) =
      -(∫ r, (fderiv ℝ φ (put i y r) (Pi.single i 1)) * G.indicator W.w (put i y r)) := by
  rcases W.upper i y with he|⟨a,ha,hm,hz⟩
  · simp [he]
  let p := fun r => φ (put i y r)
  let q := fun r => W.w (put i y r)
  let u := fun r => fderiv ℝ φ (put i y r) (Pi.single i 1)
  let z := fun r => W.d i (put i y r)
  have hc : Continuous p := h.1.continuous.comp (put_cont i y)
  have hd : Continuous q := W.wc.comp (put_cont i y)
  have hu : Continuous u := (((h.1.continuous_fderiv (by simp)).comp
    (put_cont i y)).clm_apply continuous_const)
  have hv : Continuous z := (W.dc i).comp (put_cont i y)
  have hp (r : ℝ) : HasDerivAt p (u r) r :=
    (h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (put_deriv i y r)
  have h0 : p 0 = 0 := by
    by_contra hn
    have hh := h.2.2 (subset_tsupport φ hn) i
    simp at hh
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=a)
    (fun r _ => (hp r).mul (W.wd i y r))
    (((hu.mul hd).add (hc.mul hv)).intervalIntegrable ..)
  have z0 : q a = 0 := hz
  change (∫ r in (0:ℝ)..a, u r * q r + p r * z r) = p a * q a - p 0 * q 0 at H
  rw [intervalIntegral.integral_add ((hu.mul hd).intervalIntegrable ..)
    ((hc.mul hv).intervalIntegrable ..),h0,z0,mul_zero,zero_mul,sub_zero] at H
  have hit (A B : (ι → ℝ) → ℝ) :
      (∫ r, A (put i y r) * G.indicator B (put i y r)) =
        ∫ r in (0:ℝ)..a, A (put i y r) * B (put i y r) := by
    rw [intervalIntegral.integral_of_le ha,← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      by_cases hh : r ∈ Icc 0 a <;> simp [Set.indicator,hm,hh]
  rw [hit φ (W.d i),hit (fun x => fderiv ℝ φ x (Pi.single i 1)) W.w]
  exact eq_neg_of_add_eq_zero_right H

end Wave
end RenewableSelfRevision.Placement
