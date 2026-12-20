import RenewableSelfRevision.Placement.Intervention

/-! Exact leading constants for variable reservations. The comparison
is stated for a general diverging scale and integer packet counts. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Line Finset Filter Real Topology
open scoped Classical

def coeff := π^2/8
def loss (B R : ℝ) := B^2 * (-log R)

theorem free_cost : Tendsto (fun n : ℕ => loss n (r n)) atTop (𝓝 coeff) := by
  have hh (n : ℕ) : factorB n = cos ((π/2) / ((n:ℝ)+3/2)) := by
    unfold factorB k
    congr 1
    field_simp
  apply Triangle.logarithm_scale (Eventually.of_forall factorB_pos)
  · exact (Triangle.limiting_cos (by norm_num : (0:ℝ) ≤ 3/2) (π/2)).congr fun n => (hh n).symm
  have he := Triangle.cosine_scale (by norm_num : (0:ℝ) ≤ 3/2) (π/2)
  rw [show (π/2)^2/2 = coeff by unfold coeff; ring] at he
  exact he.congr fun n => by rw [hh]

theorem fixed_cost : Tendsto (fun n : ℕ => loss n (d n)) atTop (𝓝 (4*coeff)) := by
  rw [show 4*coeff = π^2/2 by unfold coeff; ring]
  exact Triangle.logarithm_scale ((eventually_gt_atTop 0).mono fun _ h => factorA_pos h)
    (Triangle.limiting_cos (by norm_num : (0:ℝ) ≤ 2) π)
    (Triangle.cosine_scale (by norm_num : (0:ℝ) ≤ 2) π)

variable {I : Type*} {l : Filter I} {B : I → ℝ} {a c : ℝ} {f : ℕ → ℝ}
    {width N m : I → ℕ} (hB : Tendsto B l atTop)

include hB
theorem grow (hw : Tendsto (fun i => (width i:ℝ) / B i) l (𝓝 a)) (ha : 0 < a) :
    Tendsto width l atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine (hw.pos_mul_atTop ha hB).congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem scale (hw : Tendsto (fun i => (width i:ℝ) / B i) l (𝓝 a)) (ha : 0 < a)
    (hf : Tendsto (fun n : ℕ => loss n (f n)) atTop (𝓝 c)) :
    Tendsto (fun i => loss (B i) (f (width i))) l (𝓝 (c/a^2)) := by
  have hu := grow hB hw ha
  refine ((hf.comp hu).div (hw.pow 2) (by positivity)).congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_gt_atTop 0)] with i hi hj
  have hp : (0:ℝ) < width i := Nat.cast_pos.mpr hj
  simp only [Pi.div_apply,Function.comp_apply,loss]
  field_simp

variable {α : ℝ} (hN : Tendsto (fun i => (N i:ℝ) / B i) l (𝓝 1))
    (hm : Tendsto (fun i => (m i:ℝ) / B i) l (𝓝 α)) (ha : α < 1)

include hN hm ha

theorem admissible : ∀ᶠ i in l, m i < N i := by
  filter_upwards [hB.eventually (eventually_gt_atTop 0),hm.eventually_lt hN ha]
    with i hi hs
  exact_mod_cast (div_lt_div_iff_of_pos_right hi).mp hs

theorem usable : Tendsto (fun i => ((N i - m i:ℕ):ℝ) / B i) l (𝓝 (1-α)) := by
  refine (hN.sub hm).congr' ?_
  filter_upwards [admissible hB hN hm ha] with i hi
  rw [Nat.cast_sub hi.le,sub_div]

omit hB hN hm ha in
theorem add_cost {p q : I → ℝ} {u w : ℝ}
    (hp : Tendsto (fun i => loss (B i) (p i)) l (𝓝 u))
    (hq : Tendsto (fun i => loss (B i) (q i)) l (𝓝 w))
    (h1 : ∀ᶠ i in l, 0 < p i) (h2 : ∀ᶠ i in l, 0 < q i) :
    Tendsto (fun i => loss (B i) (p i*q i)) l (𝓝 (u+w)) := by
  refine (hp.add hq).congr' ?_
  filter_upwards [h1,h2] with i hi hj
  simp only [loss,log_mul hi.ne' hj.ne']
  ring

theorem table :
    Tendsto (fun i => loss (B i) (r (N i-m i)*r (N i))) l
      (𝓝 (coeff * ((1-α)⁻¹^2+1))) ∧
    Tendsto (fun i => loss (B i) (d (N i-m i)*r (N i))) l
      (𝓝 (coeff * (4*(1-α)⁻¹^2+1))) ∧
    Tendsto (fun i => loss (B i) (d (N i)*r (N i-m i))) l
      (𝓝 (coeff * (4+(1-α)⁻¹^2))) := by
  have hu := usable hB hN hm ha
  have h1 := scale hB hN zero_lt_one free_cost
  have h2 := scale hB hN zero_lt_one fixed_cost
  have h3 := scale hB hu (sub_pos.mpr ha) free_cost
  have h4 := scale hB hu (sub_pos.mpr ha) fixed_cost
  simp only [one_pow,div_one] at h1 h2
  have hp := admissible hB hN hm ha
  have hn : ∀ᶠ i in l, 0 < d (N i) := hp.mono fun _ h => factorA_pos (by omega)
  have hl : ∀ᶠ i in l, 0 < d (N i-m i) :=
    hp.mono fun _ h => factorA_pos (Nat.sub_pos_of_lt h)
  convert And.intro (add_cost h3 h1 (Eventually.of_forall fun _ => factorB_pos _)
    (Eventually.of_forall fun _ => factorB_pos _))
    (And.intro (add_cost h4 h1 hl (Eventually.of_forall fun _ => factorB_pos _))
      (add_cost h2 h3 hn (Eventually.of_forall fun _ => factorB_pos _))) using 3 <;>
      congr 2 <;> rw [inv_pow] <;> ring


def contrast (B : ℝ) (N m : ℕ) :=
  loss B (d (N-m)*r N) - loss B (d N*r (N-m))

theorem gap : Tendsto (fun i => contrast (B i) (N i) (m i)) l
      (𝓝 (3*coeff*((1-α)⁻¹^2 - 1))) := by
  obtain ⟨_,h1,h2⟩ := table hB hN hm ha
  convert h1.sub h2 using 2
  ring

theorem macroscopic (hα : 0 < α) : ∀ᶠ i in l,
    loss (B i) (d (N i)*r (N i-m i)) < loss (B i) (d (N i-m i)*r (N i)) := by
  have hh : 1 < (1-α)⁻¹ := (one_lt_inv₀ (sub_pos.mpr ha)).mpr (by linarith)
  have hc : 0 < coeff := by unfold coeff; positivity
  have he : 0 < (1-α)⁻¹^2 - 1 := by nlinarith
  exact ((gap hB hN hm ha).eventually_const_lt (by positivity)).mono
    fun _ h => sub_pos.mp h

omit hm ha in
theorem fixed_bill (m₀ : ℕ) :
    Tendsto (fun i => contrast (B i) (N i) m₀) l (𝓝 0) := by
  simpa only [sub_zero,inv_one,one_pow,sub_self,mul_zero] using
    gap hB hN (m:=fun _ => m₀) (tendsto_const_nhds.div_atTop hB) zero_lt_one

end RenewableSelfRevision.Placement
