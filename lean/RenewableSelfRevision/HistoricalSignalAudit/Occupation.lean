import RenewableSelfRevision.HistoricalSignalAudit.Success
import RenewableSelfRevision.HistoricalInformation.Innovation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Occupation
open Real Set Filter Topology Finset Renewal.Hit HistoricalInformation
open Predictor Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Operator Classical
variable {S : Type} [Fintype S] {Q P : Matrix S S ℝ} {a : ℝ} {j : S → ℝ}

theorem cell (P : Matrix S S ℝ) (i k : S) (n : ℕ) :
    flux P (Pi.single k 1) n i = (P^n) i k := by
  have he (v : S → ℝ) : flux P v n = (P^n) *ᵥ v := by
    induction n with
    | zero => rw [pow_zero,one_mulVec];rfl
    | succ n ih =>
      rw [pow_succ',←mulVec_mulVec,←ih]
      rfl
  rw [he,mulVec_single_one,col_apply]

theorem dies (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (i k : S) :
    Tendsto (fun n => flux (Step Q a) (Pi.single k 1) n i) atTop (𝓝 0) := by
  have hb (x) : a⁻¹*j x + ∑ y, Step Q a x y = 1 := by
    rw [←hs,neg_mulVec,Pi.neg_apply,Matrix.mulVec,dotProduct]
    simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,
      mul_one,←mul_sum,Matrix.one_apply]
    simp
  have ht := limit (j:=a⁻¹ • j) hp.nn
    (fun z => mul_nonneg (by positivity) (hj z)) (fun z => (hb z).le) i
  rw [mass_one hq ha hp hj hs] at ht
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ht
  simp only [sub_self] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  · intro n
    simp only [cell]
    exact (hp.pow n).nn _ _
  intro n
  have he := lost (j:=a⁻¹ • j) (P:=Step Q a) hb n i
  suffices hh : flux (Step Q a) (Pi.single k 1) n i ≤ flux (Step Q a) (fun _ => 1) n i by
    exact le_sub_iff_add_le'.mpr ((add_le_add_left hh _).trans he.le)
  clear he ht hl
  induction n generalizing i with
  | zero =>
    simp only [flux,Pi.single_apply]
    split <;> simp
  | succ n ih =>
    rw [flux,flux]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih x) (hp.nn i x)

theorem discrete (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (i k : S) :
    HasSum (fun n : ℕ => a⁻¹ * (Step Q a ^ n) i k) ((-Q)⁻¹ i k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (inv_nonneg.mpr ha.le)
      ((hp.pow n).nn i k))]
  let v : S → ℝ := Pi.single k 1
  have hx (n : ℕ) :
      ∑ m ∈ range n, a⁻¹ * (Step Q a ^ m) i k =
        ((-Q)⁻¹ *ᵥ (v - flux (Step Q a) v n)) i := by
    have hh : a⁻¹ • byTime (Step Q a) v n = (-Q)⁻¹ *ᵥ (v - flux (Step Q a) v n) := by
      apply solve hq ha
      rw [mulVec_smul,←smul_sub,flux_start]
    rw [←hh,Pi.smul_apply,smul_eq_mul,finite_flux,mul_sum]
    simp only [v,cell]
  have hl : Tendsto (fun n => ((-Q)⁻¹ *ᵥ (v - flux (Step Q a) v n)) i)
      atTop (𝓝 (((-Q)⁻¹ *ᵥ v) i)) := by
    apply tendsto_finset_sum
    intro x _
    have ht := (tendsto_const_nhds (x := v x)).sub (dies hq ha hp hj hs x k)
    rw [sub_zero] at ht
    exact ht.const_mul _
  simp_rw [hx]
  simpa only [v,mulVec_single_one,col_apply] using hl

theorem poisson_area (ha : 0 < a) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), poisson (a*t) n) = a⁻¹ := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) ha
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial,Real.rpow_add (by positivity),
    Real.rpow_natCast, Real.rpow_one] at hh
  simp_rw [Real.rpow_natCast] at hh
  calc
    _ = ∫ t in Ioi (0 : ℝ), (a^n / n.factorial) * (t^n * Real.exp (-(a*t))) := by
      congr 1
      ext t
      rw [poisson,mul_pow]
      ring
    _ = _ := by
      rw [integral_const_mul,hh,div_pow,one_pow]
      field_simp

theorem entry (ha : 0 < a) (Q : Matrix S S ℝ) (i k : S) (t : ℝ) :
    HasSum (fun n : ℕ => poisson (a*t) n * (Step Q a ^ n) i k) (flow Q t i k) := by
  let L : Matrix S S ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun M => M i k
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  exact L.hasSum (uniformization Q ha t)

theorem occupation (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (i k : S) :
    (∫ t in Ioi (0 : ℝ), flow Q t i k) = (-Q)⁻¹ i k := by
  let F : ℕ → ℝ → ℝ := fun n t => poisson (a*t) n * (Step Q a ^ n) i k
  have hi (n) : IntegrableOn (F n) (Ioi 0) := by
    have hh : IntegrableOn (fun t => poisson (a*t) n) (Ioi 0) := by
      by_contra hn
      have hz := poisson_area ha n
      rw [integral_undef hn] at hz
      exact inv_ne_zero ha.ne' hz.symm
    exact hh.mul_const _
  have hx (n) : (∫ t in Ioi (0 : ℝ), F n t) = a⁻¹ * (Step Q a ^ n) i k := by
    simp only [F,integral_mul_const,poisson_area ha]
  have hl : HasSum (fun n => ∫ t in Ioi (0 : ℝ), F n t) ((-Q)⁻¹ i k) :=
    (discrete hq ha hp hj hs i k).congr_fun hx
  have hnorm : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    apply hl.summable.congr
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh : 0 ≤ F n t := mul_nonneg (poisson_nn (mul_nonneg ha.le ht.le) n)
      ((hp.pow n).nn i k)
    rw [Real.norm_eq_abs,abs_of_nonneg hh]
  have ht := hasSum_integral_of_summable_integral_norm hi hnorm
  rw [←ht.unique hl]
  congr 1
  ext t
  exact (entry ha Q i k t).tsum_eq.symm

end RenewableSelfRevision.HistoricalSignalAudit.Occupation
