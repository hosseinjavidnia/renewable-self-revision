import RenewableSelfRevision.Boundary.Wait
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exposure is paid at the instant of use. No later receipt enters
the feasible set. Costs after commitment belong in H and L. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Exposure
open Set Real Filter Topology

def V (H L k d t : ℝ) := exp (-d*t) * (H-(H-L)*exp (-k*t)/2)
def slope (H L k d t : ℝ) := (k+d)*(H-L)/2 * exp (-k*t) - d*H
def peak (H L k d : ℝ) := log ((k+d)*(H-L)/(2*d*H))/k

theorem revealing (H L k d t : ℝ) :
    probe (exp (-(d*t))) (1-exp (-(k*t))) ((H+L)/2) H = V H L k d t := by
  unfold probe V
  rw [neg_mul,neg_mul]
  ring

theorem zero (H L k d : ℝ) : V H L k d 0 = (H+L)/2 := by
  simp only [V,mul_zero,exp_zero]
  ring

theorem derivative (H L k d t : ℝ) :
    HasDerivAt (V H L k d) (exp (-d*t) * slope H L k d t) t := by
  have he (c : ℝ) : HasDerivAt (fun x => exp (-c*x)) (exp (-c*t)*(-c)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-c)).exp
  convert (he d).mul ((((he k).const_mul (H-L)).div_const 2).const_sub H) using 1
  unfold slope
  ring

variable {H L k d T t : ℝ}

theorem gain : 0 < slope H L k d 0 ↔ d*(H+L) < k*(H-L) := by
  simp only [slope,mul_zero,exp_zero]
  constructor <;> intro h <;> linarith

theorem no_gain (hl : L < H) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (h : k*(H-L) ≤ d*(H+L)) (ht : 0 ≤ t) : V H L k d t ≤ (H+L)/2 := by
  have ha : AntitoneOn (V H L k d) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ =>
      (derivative _ _ _ _ x).continuousAt.continuousWithinAt)
    · exact fun x _ => (derivative _ _ _ _ x).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(derivative H L k d x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have hu := mul_le_of_le_one_right
      (div_nonneg (mul_nonneg (add_nonneg hk hd) (sub_nonneg.mpr hl.le))
        (by norm_num : (0:ℝ) ≤ 2))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
        (le_of_lt (mem_Ioi.mp hx))))
    unfold slope
    linarith
  rw [←zero H L k d]
  exact ha left_mem_Ici ht ht

theorem onset (hl : L < H) (hk : 0 ≤ k) (hd : 0 ≤ d)
    {allowed : ℝ → Prop} (down : ∀ t, allowed t → ∀ u, 0 ≤ u → u ≤ t → allowed u) :
    (∃ t, 0 < t ∧ allowed t ∧ (H+L)/2 < V H L k d t) ↔
      d*(H+L) < k*(H-L) ∧ (∃ t, 0 < t ∧ allowed t) := by
  constructor
  · rintro ⟨t,ht,ha,hv⟩
    exact ⟨lt_of_not_ge (fun h => hv.not_ge (no_gain hl hk hd h ht.le)),t,ht,ha⟩
  rintro ⟨hg,t,ht,ha⟩
  have hc : Continuous (slope H L k d) := by unfold slope; fun_prop
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto 0).eventually_const_lt (gain.mpr hg))
  let s := min (ε/2) t
  have hs : 0 < s := lt_min (by positivity) ht
  have hm : StrictMonoOn (V H L k d) (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ =>
      (derivative _ _ _ _ x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(derivative _ _ _ _ _).deriv]
    refine mul_pos (exp_pos _) (he ?_)
    rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
    exact hx.2.trans ((min_le_left _ _).trans_lt (by linarith))
  refine ⟨s,hs,down t ha _ hs.le (min_le_right _ _),?_⟩
  rw [←zero H L k d]
  exact hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs

theorem longest (hl : L < H) (hk : 0 < k) : StrictMono (V H L k 0) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(derivative _ _ _ _ _).deriv,slope,add_zero,zero_mul,sub_zero]
  exact mul_pos (exp_pos _)
    (mul_pos (div_pos (mul_pos hk (sub_pos.mpr hl)) (by norm_num)) (exp_pos _))

theorem stationary (hL : 0 ≤ L) (hl : L < H) (hk : 0 < k) (hd : 0 < d) :
    slope H L k d (peak H L k d) = 0 := by
  have hH := hL.trans_lt hl
  have hu := sub_pos.mpr hl
  rw [slope,peak,neg_mul,mul_div_cancel₀ _ hk.ne',exp_neg,exp_log (by positivity)]
  field_simp
  ring

theorem slope_anti (hl : L < H) (hk : 0 < k) (hd : 0 < d) :
    StrictAnti (slope H L k d) := by
  intro x y h
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos hk)))
      (div_pos (mul_pos (add_pos hk hd) (sub_pos.mpr hl)) (by norm_num))) _

theorem peak_pos (hL : 0 ≤ L) (hl : L < H) (hk : 0 < k) (hd : 0 < d) :
    0 < peak H L k d ↔ d*(H+L) < k*(H-L) := by
  rw [←gain,←(slope_anti hl hk hd).lt_iff_gt (a:=peak H L k d) (b:=0),
    stationary hL hl hk hd]

theorem optimum (hL : 0 ≤ L) (hl : L < H) (hk : 0 < k) (hd : 0 < d) (hT : 0 ≤ T) :
    let τ := min T (max 0 (peak H L k d))
    τ ∈ Icc 0 T ∧ ∀ t ∈ Icc (0:ℝ) T, t ≠ τ → V H L k d t < V H L k d τ := by
  have hx := stationary hL hl hk hd
  have hm := slope_anti hl hk hd
  have hu : StrictMonoOn (V H L k d) (Iic (peak H L k d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) (fun x _ =>
      (derivative _ _ _ _ x).continuousAt.continuousWithinAt)
    rw [interior_Iic]
    intro x hx'
    rw [(derivative _ _ _ _ x).deriv]
    exact mul_pos (exp_pos _) (hx.symm.trans_lt (hm (mem_Iio.mp hx')))
  have hv : StrictAntiOn (V H L k d) (Ici (peak H L k d)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ =>
      (derivative _ _ _ _ x).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx'
    rw [(derivative _ _ _ _ x).deriv]
    exact mul_neg_of_pos_of_neg (exp_pos _) ((hm (mem_Ioi.mp hx')).trans_eq hx)
  intro τ
  refine ⟨⟨le_min hT (le_max_left _ _),min_le_left _ _⟩,fun x h e => ?_⟩
  rcases e.lt_or_gt with he|he
  · have hh : τ ≤ peak H L k d := by
      unfold τ at *
      rw [lt_min_iff] at he
      rw [lt_max_iff] at he
      exact (min_le_right _ _).trans (max_le (h.1.trans (he.2.resolve_left h.1.not_gt).le) le_rfl)
    exact hu (he.le.trans hh) hh he
  have hh : peak H L k d ≤ τ := by
    rw [show τ = max 0 (peak H L k d) from min_eq_right
      ((min_lt_iff.mp he).resolve_left h.2.not_gt |>.le.trans h.2)]
    exact le_max_right _ _
  exact hv hh (hh.trans he.le) he

end RenewableSelfRevision.Boundary.Exposure
