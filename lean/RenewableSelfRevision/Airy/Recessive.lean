import RenewableSelfRevision.Airy.Equation
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A decaying Airy solution normalized to one at zero. The Wronskian
shows that U/V decreases and U'/V' increases on the positive half-line.
Their common limiting slope selects the decaying solution. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology

variable {x : ℝ}

theorem V_lower (hx : 0 ≤ x) : x ≤ V x := by simpa using curve_lower hx 1
theorem V'_lower (hx : 0 ≤ x) : 1 ≤ V' x := by simpa using tangent_lower hx 1
theorem U_lower (hx : 0 ≤ x) : 1 ≤ U x := by simpa using curve_lower hx 0

theorem V_pos (hx : 0 < x) : 0 < V x := hx.trans_le (V_lower hx.le)
theorem V'_pos (hx : 0 ≤ x) : 0 < V' x := one_pos.trans_le (V'_lower hx)

theorem decreasing : StrictAntiOn (fun t => U t/V t) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => U s/V s) (-1/(V t)^2) t := by
    refine ((dU t).div (dV t) (V_pos ht).ne').congr_deriv ?_
    congr 1
    linarith [wronskian t]
  refine strictAntiOn_of_hasDerivWithinAt_neg (f':=fun t => -1/(V t)^2)
    (convex_Ioi _) (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (V_pos (interior_subset ht)))

theorem increasing : MonotoneOn (fun t => U' t/V' t) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => U' s/V' s) (t/(V' t)^2) t := by
    refine ((dU' t).div (dV' t) (V'_pos ht).ne').congr_deriv ?_
    congr 1
    linarith [congrArg (fun x => t*x) (wronskian t)]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => t/(V' t)^2)
    (convex_Ici _) (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => div_nonneg (interior_subset ht) (sq_nonneg _))

theorem ratio_lt (hx : 0 < x) : U' x/V' x < U x/V x := by
  rw [div_lt_div_iff₀ (V'_pos hx.le) (V_pos hx)]
  linarith [wronskian x]

def slopes := (fun t => U t/V t) '' Ioi (0:ℝ)
def beta := sInf slopes
def ai (x : ℝ) := U x-beta*V x
def ai' (x : ℝ) := U' x-beta*V' x

theorem slopes_ne : slopes.Nonempty := ⟨_,(1:ℝ),show (0:ℝ) < 1 from one_pos,rfl⟩

theorem lower_bound (hx : 0 ≤ x) : U' x/V' x ∈ lowerBounds slopes := by
  rintro _ ⟨t,ht,rfl⟩
  change 0 < t at ht
  rcases le_total x t with h|h
  · exact (increasing hx (le_of_lt ht) h).trans (ratio_lt ht).le
  have hp := lt_of_lt_of_le ht h
  exact (ratio_lt hp).le.trans (decreasing.antitoneOn ht hp h)

theorem ai_pos (hx : 0 ≤ x) : 0 < ai x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [ai,U,V,curve_zero]
  have hu : beta ≤ U (x+1)/V (x+1) :=
    csInf_le ⟨_,lower_bound (x:=0) le_rfl⟩ ⟨x+1,show 0 < x+1 by linarith,rfl⟩
  have hh : beta < U x/V x := lt_of_le_of_lt hu
    (decreasing h (by exact lt_trans h (lt_add_one _)) (lt_add_one _))
  exact sub_pos.mpr ((lt_div_iff₀ (V_pos h)).mp hh)

theorem ai'_nonpos (hx : 0 ≤ x) : ai' x ≤ 0 := by
  have he : U' x/V' x ≤ beta := le_csInf slopes_ne (lower_bound hx)
  exact sub_nonpos.mpr ((div_le_iff₀ (V'_pos hx)).mp he)

theorem dai (x : ℝ) : HasDerivAt ai (ai' x) x := (dU x).sub ((dV x).const_mul beta)
theorem dai' (x : ℝ) : HasDerivAt ai' (x*ai x) x := by
  refine ((dU' x).sub ((dV' x).const_mul beta)).congr_deriv ?_
  unfold ai
  ring

@[simp] theorem ai_zero : ai 0 = 1 := by simp [ai,U,V,curve_zero]

theorem ai_wronskian (x : ℝ) : ai x*V' x-ai' x*V x = 1 := by
  unfold ai ai'
  linarith [wronskian x]

theorem ai_continuous : Continuous ai := continuous_iff_continuousAt.mpr fun x => (dai x).continuousAt
theorem ai'_continuous : Continuous ai' :=
  continuous_iff_continuousAt.mpr fun x => (dai' x).continuousAt

theorem ai_decreasing : AntitoneOn ai (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) ai_continuous.continuousOn
    (fun t _ => (dai t).hasDerivWithinAt) fun _ ht => ai'_nonpos (interior_subset ht)

end RenewableSelfRevision.Airy
