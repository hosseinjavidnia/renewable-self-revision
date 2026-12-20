import RenewableSelfRevision.RobinPass.Connect
import RenewableSelfRevision.Robin.Continuous
import RenewableSelfRevision.Robin.Bounds

/-! The three unit transition costs are independent of the duration T.
The central width approaches w only after the large-time limit. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient LogConcave Service Upper MeasureTheory Filter Topology Set
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  {T w δ a b x r : ℝ} {H : Set ℝ}

def rate (w : ℝ) :=
  (energy D g:ℝ)/2 - loss Robin.eigen (variance R D) w (R (drift D g) ())

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem rate_continuous (hw : 0 < w) : ContinuousAt (rate R D g) w := by
  unfold rate loss
  have hc := Robin.continuous_eigen
  fun_prop (disch := positivity)

theorem pressure_formula (hv : 0 < variance R D) (hw : 0 < w) :
    fullPressure R (interval w) D g = rate R D g w :=
  interval_formula R D g Robin.eigen Robin.upper_bound Robin.lower_bound hv hw

theorem unit_pressure (hv : 0 < variance R D) :
    fullPressure R (box Unit) D g = (energy D g:ℝ)/2 -
      ((R (drift D g) ())^2/(2*variance R D) +
        variance R D/2 * Robin.eigen (R (drift D g) ()/variance R D)) :=
  unit_formula R D g Robin.eigen Robin.upper_bound Robin.lower_bound hv

theorem full_rate (hv : 0 < variance R D) (hw : 0 < w) :
    Tendsto (fun T => Real.log (fullMass R (interval w) D g T)/T) atTop (𝓝 (rate R D g w)) :=
  interval_rate R D g Robin.eigen Robin.upper_bound Robin.lower_bound hv hw

omit [DecidableEq ι] in
theorem full_positive (hw : 0 < w) (ht : 0 ≤ T) :
    0 < fullMass R (interval w) D g T :=
  full_pos R _ D g (dilate_down hw box_geometry.down) (dilate_nonneg hw box_geometry.nn)
    (interval_closed w) hw (interval_start hw) ht

theorem chain_lower (hv : 0 < variance R D) (hd : 0 < δ) (hw : 0 < w-2*δ)
    (hx : x ∈ Icc 0 (w-δ)) (ha : 0 ≤ a) (hb : b ≤ w) (hab : 4*δ < b-a)
    (hH : MeasurableSet H) (hi : Ioo a b ⊆ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 0 ≤ T →
      c * fullMass R (interval (w-2*δ)) D g T ≤ episode R D g (T+3) w x H := by
  obtain ⟨c,hc,h⟩ := drain R D g hv hd hw
  obtain ⟨d,hd',h'⟩ := lift_to R D g hv hd ha hb hab hH hi
  refine ⟨c*c*d,by positivity,?_⟩
  intro T ht
  have hm := (full_positive R D g hw ht).le
  have h1 := episode_join R D g x zero_le_one ht measurableSet_Icc hm
    (fun _ hx' => central_lower R D g ht hw hx')
  have h2 := episode_join R D g x (add_nonneg zero_le_one ht) zero_le_one measurableSet_Icc hc.le h
  have h3 := episode_join R D g x (add_nonneg (add_nonneg zero_le_one ht) zero_le_one)
    zero_le_one hH hd'.le h'
  rw [show T+3 = 1+T+1+1 by ring,mul_right_comm (c*c) d,mul_right_comm c c]
  refine le_trans ?_ h3
  apply mul_le_mul_of_nonneg_right _ hd'.le
  refine le_trans ?_ h2
  apply mul_le_mul_of_nonneg_right _ hc.le
  exact (mul_le_mul_of_nonneg_right (h x hx) hm).trans h1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem choose_margin (hx : 0 ≤ x) (hx' : x < w) (hab : a < b)
    (hr : r < rate R D g w) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < w-2*δ ∧ x ∈ Icc 0 (w-δ) ∧
      4*δ < b-a ∧ r < rate R D g (w-2*δ) := by
  have hw := hx.trans_lt hx'
  have hu : ContinuousAt (fun d : ℝ => rate R D g (w-2*d)) 0 :=
    (show ContinuousAt (rate R D g) (w-2*0) by simpa using rate_continuous R D g hw).comp (f:=fun d : ℝ => w-2*d)
      (by fun_prop : ContinuousAt (fun d : ℝ => w-2*d) 0)
  have he := hu.tendsto.eventually_const_lt (show r < _ by simpa using hr)
  have hf : ∀ᶠ d : ℝ in 𝓝 0, d < min (w/2) (min (w-x) ((b-a)/4)) :=
    gt_mem_nhds (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  obtain ⟨δ,h,h'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hf.and he) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, _).and self_mem_nhdsWithin).exists
  simp only [lt_min_iff] at h
  exact ⟨δ,h',by linarith [h.1.1],⟨hx,by linarith [h.1.2.1]⟩,by linarith [h.1.2.2],h.2⟩

end RenewableSelfRevision.RobinPass
