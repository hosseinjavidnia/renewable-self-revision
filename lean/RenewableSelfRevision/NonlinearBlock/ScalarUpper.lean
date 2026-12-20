import RenewableSelfRevision.NonlinearBlock.Scalar

/-! The shortfall is fixed before the time limit. Its shadow price
is charged at order one in the rescaled exponent. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock.Scalar
open Markov RobinPass Wiener Nonlinear Leak Set Filter Topology MeasureTheory
open scoped NNReal Classical
variable {ℓ a δ B u r T d : ℝ}

def windowTest (ℓ a B ε : ℝ) := test ℓ a B (ε*B)
def fixed (ℓ a δ B : ℝ) (_ : ℝ) := test ℓ a B δ

theorem charges {z : ℝ} (hz : 0 ≤ z) :
    Upper.Current Q Y (price z) (windowTest ℓ a) z := by
  intro B ε hB _ i w _ h
  have hh := mul_le_mul_of_nonneg_left h.2 hz
  change _ ≤ z * Q.accumulated Y i w
  exact le_trans (by field_simp; linarith) hh

theorem access :
    ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
      windowTest ℓ a B ε i w → possible Q (book ℓ) (box a) B 0 i w := by
  refine Eventually.of_forall fun B _ _ _ w _ h => ⟨0,le_rfl,?_⟩
  exact fun y hy => ⟨y,(safe ℓ B a 0 le_rfl w).mpr h.1 hy,(dist_self _).le⟩

theorem upper (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (hd : ℓ*(1-a) < δ)
    (hr : optimum ℓ a δ < r) :
    Upper.Ordered Q.weightPath (fixed ℓ a δ) 0 r := by
  obtain ⟨z,hz,he⟩ := (Leak.minimum hl ha hd).1
  have hv : 0 < δ := lt_of_le_of_lt (mul_nonneg hl.le (sub_nonneg.mpr ha')) hd
  have hf : Upper.Factor Q Q.weightPath (windowTest ℓ a) 0 0 0 :=
    fun _ _ _ _ _ _ _ => by simp
  have hn : ∀ x ∈ box a, 0 ≤ x := fun _ h => h.1
  have hs : Function.Surjective (X.comp (Lower.lawMap Q () Y)) := by rw [driver]; exact Leak.rank
  have he' : pressure (Lower.lawMap Q () Y) X (drain ℓ) (box a) (price z) < r-z*δ := by
    rw [driver,lt_sub_iff_add_lt]
    exact he.trans_lt hr
  obtain ⟨q,hq,h⟩ := finite_upper Q () Y X (book ℓ) (drain_lip hl.le) (drain_ordered hl.le)
    (Leak.domain ha) hn (tracks_direct Q () Y X) centered' hs _ (tendsto_const_nhds (x:=(0:ℝ)))
    hf (charges hz) access he'
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with B hB hb
  obtain ⟨k,hk⟩ := hB
  have hq' := div_lt_div_of_pos_right (lt_sub_iff_add_lt.mp hq) (show 0 < B^2 by positivity)
  have heq : 0 + q/B^2 + (0 + B⁻¹*z)*(δ/B) = (q+z*δ)/B^2 := by field_simp; ring
  filter_upwards [Upper.remove_costs hq' 0 k] with ε hε
  filter_upwards [hε] with n hn' i
  have hu := hk (δ/B) (by positivity) n i
  rw [windowTest,div_mul_cancel₀ _ hb.ne',heq] at hu
  simp only [zero_mul,add_zero] at hn'
  rw [zero_add]
  exact hu.trans (Real.exp_le_exp.mpr hn'.le)

end RenewableSelfRevision.NonlinearBlock.Scalar
