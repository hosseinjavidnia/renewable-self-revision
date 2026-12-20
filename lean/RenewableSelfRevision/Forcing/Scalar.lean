import RenewableSelfRevision.Reversal.Check
import RenewableSelfRevision.Robin.Param

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Set

def bias (x : ℝ) := tanh (x/2)
def price (x : ℝ) := x*bias x
def slope (x : ℝ) := cosh (x/2)^2 - Robin.gamma (x/2)
def gap (a x : ℝ) := price x - slope a * bias x^2

theorem bias_pos {x : ℝ} (hx : 0 < x) : 0 < bias x := by
  rw [bias,tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr (half_pos hx)) (cosh_pos _)

theorem slope_pos {x : ℝ} (hx : 0 < x) : 0 < slope x := by
  rw [slope,Robin.gamma,neg_mul,neg_div,sub_neg_eq_add]
  have hs := sinh_pos_iff.mpr (half_pos hx)
  have hc := cosh_pos (x/2)
  positivity

theorem slope_mono : StrictMonoOn slope (Ioi 0) := by
  intro x hx y hy h
  have hp := half_pos (show 0 < x from hx)
  have hq := half_pos (show 0 < y from hy)
  have hl : x/2 < y/2 := by linarith
  unfold slope
  exact sub_lt_sub (by gcongr; exact Real.cosh_strictMonoOn hp.le hq.le hl)
    (Robin.gamma_anti hp hq hl)

theorem derivative (x : ℝ) : HasDerivAt bias ((1/2)/cosh (x/2)^2) x := by
  have he : HasDerivAt (fun z : ℝ => z/2) (1/2) x :=
    (hasDerivAt_id' x).div_const 2
  unfold bias
  simp only [tanh_eq_sinh_div_cosh]
  convert (he.sinh.div he.cosh (cosh_pos (x/2)).ne') using 1
  dsimp
  congr 1
  linear_combination -(1/2)*cosh_sq_sub_sinh_sq (x/2)

theorem bias_mono : StrictMono bias := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(derivative x).deriv]
  have := cosh_pos (x/2)
  positivity

theorem exists_price {s : ℝ} (hs : 0 < s) : ∃! a, 0 < a ∧ price a = s := by
  let k := max 1 (s/bias 1)
  have hb : 0 < bias 1 := bias_pos one_pos
  have hi : 1 ≤ k := le_max_left _ _
  have hp : ContinuousOn price (Icc 0 k) :=
    continuous_id.continuousOn.mul fun z _ => (derivative z).continuousAt.continuousWithinAt
  have hk : s ≤ price k :=
    ((div_le_iff₀ hb).mp (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left
      (bias_mono.monotone hi) (zero_le_one.trans hi))
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (zero_le_one.trans hi) hp
    (show s ∈ Icc (price 0) (price k) from ⟨by simpa [price] using hs.le,hk⟩)
  have hh : 0 < a := ha.1.lt_of_ne (by rintro rfl; simp [price] at he; linarith)
  refine ⟨a,⟨hh,he⟩,?_⟩
  have hm : StrictMonoOn price (Ioi 0) := by
    intro x hx y _ hl
    exact mul_lt_mul_of_pos_of_nonneg' hl (bias_mono.monotone hl.le) (bias_pos hx)
      ((show 0 < x from hx).trans hl).le
  exact fun b h => hm.injOn h.1 hh (h.2.trans he.symm)

theorem gap_cont (a : ℝ) : Continuous (gap a) :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_id.mul (derivative x).continuousAt).sub
      (continuousAt_const.mul ((derivative x).continuousAt.pow 2))

theorem gap_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (gap a) x = bias x / cosh (x/2)^2 * (slope x - slope a) := by
  have h := ((hasDerivAt_id' x).mul (derivative x)).sub
    (((derivative x).pow 2).const_mul (slope a))
  refine h.deriv.trans ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,bias,tanh_eq_sinh_div_cosh,slope,Robin.gamma]
  have hs := sinh_pos_iff.mpr (half_pos hx)
  have hc := cosh_pos (x/2)
  field_simp
  ring

theorem tangent {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gap a a ≤ gap a x ∧ (gap a a = gap a x ↔ |x| = a) := by
  have he : gap a |x| = gap a x := by
    rcases abs_choice x with h|h
    · rw [h]
    rw [h]
    simp [gap,price,bias,neg_div]
  rw [←he]
  rcases lt_trichotomy |x| a with h|h|h
  · have hm : StrictAntiOn (gap a) (Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (gap_cont a).continuousOn ?_
      rw [interior_Icc]
      intro z hz
      rw [gap_deriv _ hz.1]
      exact mul_neg_of_pos_of_neg (div_pos (bias_pos hz.1) (pow_pos (cosh_pos _) _))
        (sub_neg.mpr (slope_mono hz.1 ha hz.2))
    have ht := hm (show |x| ∈ Icc 0 a from ⟨abs_nonneg _,h.le⟩) (right_mem_Icc.mpr ha.le) h
    exact ⟨ht.le,iff_of_false ht.ne h.ne⟩
  · simp [h]
  have hm : StrictMonoOn (gap a) (Ici a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (gap_cont a).continuousOn ?_
    rw [interior_Ici]
    intro z hz
    have hp := ha.trans (show a < z from hz)
    rw [gap_deriv _ hp]
    exact mul_pos (div_pos (bias_pos hp) (pow_pos (cosh_pos _) _))
      (sub_pos.mpr (slope_mono ha hp hz))
  have ht := hm left_mem_Ici h.le h
  exact ⟨ht.le,iff_of_false ht.ne h.ne'⟩

end RenewableSelfRevision.Forcing
