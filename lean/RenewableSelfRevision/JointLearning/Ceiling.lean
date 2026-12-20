import RenewableSelfRevision.JointLearning.Caps
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

def width (C d K x : ℝ) := sqrt (K*log (C*x*(x+d))/x)

theorem endpoints_width {C d K x t : ℝ} (hc : 0 < C) (hd : 0 ≤ d)
    (hk : 0 ≤ K) (hx : 1 ≤ x) (ht : x ≤ t) :
    min (width C d K 1) (width C d K t) ≤ width C d K x := by
  by_cases he : x = 1
  · rw [he];exact min_le_left ..
  have ht' : 1 < t := (lt_of_le_of_ne hx (Ne.symm he)).trans_le ht
  have hp := sub_pos.mpr ht'
  have hu : 0 < t := by linarith
  have hv : 0 < x := by linarith
  let a := (t-x)/(t-1)
  let b := (x-1)/(t-1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hab : a+b=1 := by unfold a b;field_simp;ring
  have hxt : a+b*t=x := by unfold a b;field_simp;ring
  have hh (e : ℝ) (h : 0 ≤ e) : a*log (1+e)+b*log (t+e) ≤ log (x+e) := by
    have hg := strictConcaveOn_log_Ioi.concaveOn.2
      (show 1+e ∈ Set.Ioi (0:ℝ) from by rw [Set.mem_Ioi];positivity)
      (show t+e ∈ Set.Ioi (0:ℝ) from by rw [Set.mem_Ioi];positivity) ha hb hab
    simp only [smul_eq_mul] at hg
    rw [show a*(1+e)+b*(t+e)=x+e by linarith [congrArg (fun q => q*e) hab]] at hg
    exact hg
  let f := fun y : ℝ => K*log (C*y*(y+d))
  have hl : a*f 1+b*f t ≤ f x := by
    have h := hh 0 le_rfl
    simp only [add_zero] at h
    have hz := add_le_add h (hh d hd)
    have hw : a*log (C*1*(1+d)) + b*log (C*t*(t+d)) ≤ log (C*x*(x+d)) := by
      simp only [log_mul hc.ne' one_ne_zero,log_mul hc.ne' hu.ne',log_mul hc.ne' hv.ne',
        log_mul (mul_ne_zero hc.ne' one_ne_zero) (by positivity : 1+d ≠ 0),
        log_mul (mul_ne_zero hc.ne' hu.ne') (by positivity : t+d ≠ 0),
        log_mul (mul_ne_zero hc.ne' hv.ne') (by positivity : x+d ≠ 0)]
      linarith [congrArg (fun q => q * log C) hab]
    unfold f
    linarith [mul_le_mul_of_nonneg_left hw hk]
  let m := min (f 1/1) (f t/t)
  have h1 : m*1 ≤ f 1 := (le_div_iff₀ zero_lt_one).mp (min_le_left ..)
  have h2 : m*t ≤ f t := (le_div_iff₀ hu).mp (min_le_right ..)
  have hm : m ≤ f x / x := (le_div_iff₀ hv).mpr
    (le_trans (by linarith [congrArg (fun q => m*q) hxt])
      ((add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans hl))
  unfold width
  exact min_le_iff.mpr ((min_le_iff.mp hm).imp sqrt_le_sqrt sqrt_le_sqrt)



variable {N : ℕ} {a r : ℝ}

theorem validate_iff (hN : 0 < N) (ha : 0 < a) :
    (∃ (i : ℕ) (u : ℝ), i ∈ Set.Icc 1 N ∧ u ∈ Set.Icc 0 1 ∧ u+rad a i ≤ r) ↔
      min (rad a 1) (rad a N) ≤ r := by
  have he (t : ℝ) : width (π^2/(6*a)) 0 (1/2) t = rad a t := by
    unfold width rad
    rw [add_zero,show π^2/(6*a)*t*t = π^2*t^2/(6*a) by ring]
    congr 1;ring
  constructor
  · rintro ⟨i,u,hi,hu,h⟩
    have hh := endpoints_width (show 0 < π^2/(6*a) by positivity) le_rfl
      (show (0:ℝ) ≤ 1/2 by norm_num) (by exact_mod_cast hi.1 : (1:ℝ) ≤ i)
      (by exact_mod_cast hi.2 : (i:ℝ) ≤ N)
    simp_rw [he] at hh
    exact hh.trans (by linarith [hu.1])
  intro h
  rcases min_le_iff.mp h with h|h
  · exact ⟨1,0,⟨le_rfl,hN⟩,⟨le_rfl,zero_le_one⟩,by simpa⟩
  exact ⟨N,0,⟨hN,le_rfl⟩,⟨le_rfl,zero_le_one⟩,by simpa⟩

theorem physical_iff (hN : 0 < N) (ha : 0 < a) :
    (∃ (i : ℕ) (u : ℝ), i ∈ Set.Icc 1 N ∧ u ∈ Set.Icc (-1) 1 ∧ 0 < u-radius a i) ↔
      min (radius a 1) (radius a N) < 1 := by
  have he (t : ℝ) : width (2/a) 1 2 t = radius a t := by
    unfold width radius
    rw [show 2/a*t*(t+1) = 2*t*(t+1)/a by ring]
  constructor
  · rintro ⟨i,u,hi,hu,h⟩
    have hh := endpoints_width (show 0 < 2/a by positivity) zero_le_one
      (show (0:ℝ) ≤ 2 by norm_num) (by exact_mod_cast hi.1 : (1:ℝ) ≤ i)
      (by exact_mod_cast hi.2 : (i:ℝ) ≤ N)
    simp_rw [he] at hh
    exact hh.trans_lt (by linarith [hu.2])
  intro h
  rcases min_lt_iff.mp h with h|h
  · exact ⟨1,1,⟨le_rfl,hN⟩,⟨by norm_num,le_rfl⟩,by simpa using sub_pos.mpr h⟩
  exact ⟨N,1,⟨hN,le_rfl⟩,⟨by norm_num,le_rfl⟩,sub_pos.mpr h⟩


end RenewableSelfRevision.JointLearning
