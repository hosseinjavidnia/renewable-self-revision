import RenewableSelfRevision.HistoricalFieldClosure.Invariant

/-! No-jump motion propagates the envelope for the uptake offset. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open scoped NNReal
open HistoricalFieldAudit
namespace Noise
variable (m : Mode)

theorem delta (w : Path) (c y z s t : ℝ) :
    move m c w s t y - move m 0 w s t z =
    attenuation m (t-s) * (y-z) - (1-attenuation m (t-s))/m.a * c := by
  unfold move
  ring

theorem affine_bound (w : Path) (c y z s t : ℝ) (hst : s ≤ t) :
    |move m c w s t y - move m 0 w s t z| ≤ |y-z| + (t-s)*|c| := by
  have he : attenuation m (t-s) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.ha.le)
      (sub_nonneg.mpr hst))
  have hl : 0 ≤ attenuation m (t-s) := (exp_pos _).le
  have hu : (1-attenuation m (t-s))/m.a ≤ t-s := by
    rw [div_le_iff₀ m.ha,attenuation]
    linarith [Real.add_one_le_exp (-m.a*(t-s))]
  rw [delta]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) m.ha.le)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) he)
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

variable {ι : Type*} [Fintype ι]

theorem norm_sq (y : ι → ℝ) : ‖WithLp.toLp 2 y‖^2 = ∑ i, y i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

theorem energy_sum (u v z : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ i, u i ^ 2 ≤ a ^ 2) (hv : ∑ i, v i ^ 2 ≤ b ^ 2)
    (hz : ∀ i, |z i| ≤ |u i| + |v i|) :
    ∑ i, z i ^ 2 ≤ (a+b)^2 := by
  let U := WithLp.toLp 2 (fun i => |u i|)
  let V := WithLp.toLp 2 (fun i => |v i|)
  have hU : ‖U‖ ≤ a := by
    apply le_of_sq_le_sq _ ha
    simpa [U,norm_sq] using hu
  have hV : ‖V‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    simpa [V,norm_sq] using hv
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le U V).trans (add_le_add hU hV)) 2)
  change _ ≤ ‖WithLp.toLp 2 (fun i => |u i|+|v i|)‖^2
  rw [norm_sq]
  exact Finset.sum_le_sum (fun i _ => by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2)

def free (M : ι → Mode) (w : ι → Path) (y : ι → ℝ) (t : ℝ) (i : ι) :=
  move (M i) 0 (w i) 0 t (y i)

theorem propagate (M : ι → Mode) (w : ι → Path) (x y c : ι → ℝ) {s t B : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hb : 0 ≤ B)
    (hc : ∑ i, c i ^ 2 ≤ B^2)
    (hy : ∑ i, (y i - free M w x s i)^2 ≤ (s*B)^2) :
    ∑ i, (move (M i) (c i) (w i) s t (y i) - free M w x t i)^2 ≤ (t*B)^2 := by
  have hv : ∑ i, ((t-s)*c i)^2 ≤ ((t-s)*B)^2 := by
    simp_rw [mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have he : t*B = s*B+(t-s)*B := by ring
  rw [he]
  refine energy_sum _ _ _ (mul_nonneg hs hb) (mul_nonneg (sub_nonneg.mpr ht) hb) hy hv ?_
  intro i
  have hu := affine_bound (M i) (w i) (c i) (y i) (free M w x s i) s t ht
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  simpa only [free,move_restart] using hu

end Noise
end RenewableSelfRevision.HistoricalFieldClosure
