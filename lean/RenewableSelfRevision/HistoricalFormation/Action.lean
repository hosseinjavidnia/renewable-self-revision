import RenewableSelfRevision.HistoricalFormation.Rank

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open RenewableSelfRevision.Learning Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →L[ℝ] E} {t G L r x y δ : ℝ} {a b u : E}

theorem length {g : E} (h : g ≠ 0) (hh : ‖g‖ ≤ G) :
    ‖Q g‖ ≤ G*√(‖Q g‖^2/‖g‖^2) := by
  rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _),← mul_div_assoc]
  rw [le_div_iff₀ (norm_pos_iff.mpr h)]
  nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (Q g))]

omit [InnerProductSpace ℝ E] in
theorem prefixSafety (ht : t ∈ Set.Icc (0:ℝ) 1) (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hu : ‖u‖ ≤ G) (hh : |x| ≤ 2*δ*‖u‖) (hy : |y| ≤ L/2*t^2*‖u‖^2) :
    |t*x+y| ≤ 2*δ*G + L/2*G^2 := by
  have ht0 := ht.1
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.2]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg ht0]
  refine add_le_add ((mul_le_mul_of_nonneg_left hh ht0).trans ?_) (hy.trans ?_)
  · calc
      _ ≤ 1 * (2*δ*G) := by gcongr; exact ht.2
      _ = _ := one_mul _
  calc
    _ ≤ L/2*1*G^2 := by gcongr
    _ = _ := by ring

theorem gain (hQ : Projector Q) (ht : 0 < t) (ha : ‖a-b‖ ≤ δ)
    (hy : |y| ≤ L/2*t^2*‖Q b‖^2) :
    t*‖Q b‖*(‖Q b‖-δ) - L/2*t^2*‖Q b‖^2 ≤ ⟪a,t • Q b⟫+y := by
  have e := (abs_real_inner_le_norm (a-b) (Q b)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [inner_sub_left,hQ.energy] at e
  rw [real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp e).1 ht.le,(abs_le.mp hy).1]

theorem conflict (hQ : Projector Q) (hu : Q u = u) (h : ‖u‖ ≤ G) :
    |⟪a,u⟫| ≤ G * ‖Q a‖ := by
  calc
    _ = |⟪Q a,u⟫| := by rw [hQ.adj,hu]
    _ ≤ ‖Q a‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ G * ‖Q a‖ := by rw [mul_comm]; gcongr

theorem invisible (hQ : Projector Q) (hu : Q u = u) (h : ‖u‖ ≤ G)
    (ha : ‖a-b‖ ≤ δ) (hb : Q b = 0) (hy : |y| ≤ L/2*G^2) :
    |⟪a,u⟫+y| ≤ G * δ + L/2*G^2 := by
  have hG := (norm_nonneg u).trans h
  have hl := hQ.contract (a-b)
  rw [map_sub,hb,sub_zero] at hl
  exact (abs_add_le ..).trans (add_le_add
    ((conflict hQ hu h).trans (mul_le_mul_of_nonneg_left (hl.trans ha) hG)) hy)

omit [InnerProductSpace ℝ E] in
theorem discrepancy {v : E} (ha : ‖a-u‖ ≤ r) (hb : ‖b-v‖ ≤ r) :
    |‖a-b‖-‖u-v‖| ≤ 2*r := by
  have he := norm_sub_le (a-u) (b-v)
  rw [show (a-u)-(b-v) = (a-b)-(u-v) by abel] at he
  exact (abs_norm_sub_norm_le _ _).trans (by linarith)

theorem flag (he : |x-y| ≤ 2*r) (ht : 2*r < t) :
    (y=0 → x < t) ∧ (t+2*r < y → t < x) := by
  rw [abs_le] at he
  constructor <;> intro <;> linarith [he.1,he.2]

end RenewableSelfRevision.HistoricalFormation
