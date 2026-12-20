import RenewableSelfRevision.Energy.Sobolev

/-! The fundamental identity on an almost-everywhere line, via
integration over the two ordered halves of the square. -/
noncomputable section
namespace RenewableSelfRevision.TraceFace
open Set MeasureTheory Filter
open scoped Classical

variable {d f : ℝ → ℝ}

def tail (d : ℝ → ℝ) (r : ℝ) := -(∫ s in Ioi r, d s)

theorem tail_product (hd : Integrable d volume) :
    -2 * (∫ r, d r * tail d r) = (∫ r, d r)^2 := by
  let A := {z : ℝ × ℝ | z.1 < z.2}
  let H := A.indicator (fun z => d z.1 * d z.2)
  have hi : Integrable H (volume.prod volume) :=
    (hd.mul_prod hd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hu (r : ℝ) : (∫ s, H (r,s)) = d r * ∫ s in Ioi r, d s := by
    rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [H,A,Set.indicator])
  have hl (r : ℝ) : (∫ s, H (s,r)) = d r * ∫ s in Iic r, d s := by
    rw [integral_Iic_eq_integral_Iio,← integral_const_mul,← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp [H,A,Set.indicator,mul_comm])
  have hsum : (∫ z, H z ∂volume.prod volume) + (∫ z, H z ∂volume.prod volume) =
      (∫ r, d r)^2 := by
    calc
      _ = (∫ r, ∫ s, H (r,s)) + ∫ r, ∫ s, H (s,r) :=
        congrArg₂ (·+·) (integral_prod H hi) (integral_prod_symm H hi)
      _ = ∫ r, d r * (∫ s, d s) := by
        rw [← integral_add hi.integral_prod_left hi.integral_prod_right]
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          dsimp only
          rw [hu,hl,← mul_add,← compl_Ioi,integral_add_compl measurableSet_Ioi hd]
      _ = _ := by rw [integral_mul_const,pow_two]
  rw [← hsum,integral_prod H hi]
  simp only [hu,tail,mul_neg,integral_neg]
  ring

theorem tail_window (hs : ∀ᵐ r ∂volume, 1 < r → d r = 0) {r : ℝ} (hr : 0 ≤ r) :
    tail d r = -(∫ s in (0:ℝ)..2, d (r+s)) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,intervalIntegral.integral_of_le (by linarith)]
  unfold tail
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioi]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hs] with s h
  by_cases h' : s ≤ r+2
  · simp [Set.indicator,h']
  simp [Set.indicator,h (by linarith)]

theorem tail_continuous (hd : Integrable d volume)
    (hs : ∀ᵐ r ∂volume, 1 < r → d r = 0) :
    ContinuousOn (tail d) (Ici 0) := by
  have hc := intervalIntegral.continuous_primitive (fun _ _ => hd.intervalIntegrable) 0
  refine ((hc.sub (hc.comp (continuous_id.add (continuous_const (y:=(2:ℝ)))))).continuousOn
    (s:=Ici 0)).congr ?_
  intro r hr
  rw [tail_window hs hr,intervalIntegral.integral_comp_add_left,add_zero]
  dsimp only [Function.comp_apply,id]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a:=0) (b:=r) (c:=r+2) hd.intervalIntegrable hd.intervalIntegrable]
  abel

theorem tail_flux (hd : Integrable d volume) (h0 : ∀ᵐ r ∂volume, r < 0 → d r = 0)
    (hf : ∀ᵐ r ∂volume, 0 ≤ r → f r = tail d r) :
    -2 * (∫ r, d r * f r) = tail d 0 ^ 2 := by
  have he : (∫ r in Ici (0:ℝ), d r) = ∫ r, d r :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (h0.mono fun _ h h' => h (lt_of_not_ge h'))
  unfold tail
  rw [neg_sq,← integral_Ici_eq_integral_Ioi,he,← tail_product hd]
  apply congrArg (fun z => -2 * z)
  apply integral_congr_ae
  filter_upwards [h0,hf] with r hr hs
  rcases le_or_gt 0 r with h|h
  · rw [hs h]
  rw [hr h,zero_mul,zero_mul]

end RenewableSelfRevision.TraceFace
