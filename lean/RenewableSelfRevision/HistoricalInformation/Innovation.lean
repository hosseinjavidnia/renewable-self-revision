import RenewableSelfRevision.Renewal.Hit
import RenewableSelfRevision.Predictor.Poisson
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set Filter Topology Finset RenewableSelfRevision.Renewal RenewableSelfRevision.Renewal.Hit
open RenewableSelfRevision.Predictor Matrix
open scoped Matrix Classical
variable {S : Type} [Fintype S] {Q P : Matrix S S ℝ} {a : ℝ} {j : S → ℝ}

theorem flux_start (P : Matrix S S ℝ) (j : S → ℝ) (n : ℕ) :
    byTime P j n - P *ᵥ byTime P j n = j - flux P j n := by
  ext x
  change byTime P j n x - ∑ y,P x y * byTime P j n y = j x - flux P j n x
  have he : byTime P j (n+1) x = byTime P j n x + flux P j n x := by
    rw [finite_flux,finite_flux,sum_range_succ]
  rw [byTime] at he
  linarith

theorem solve (hq : IsUnit (-Q).det) (ha : 0 < a) {v b : S → ℝ}
    (hv : v - Step Q a *ᵥ v = a⁻¹ • b) : v = (-Q)⁻¹ *ᵥ b := by
  rw [Step,add_mulVec,one_mulVec,smul_mulVec,sub_add_cancel_left] at hv
  have h : (-Q) *ᵥ v = b := by
    rw [neg_mulVec]
    ext x
    have hh := congrFun hv x
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
    exact mul_left_cancel₀ (inv_ne_zero ha.ne') (by linarith)
  rw [←h,mulVec_mulVec,nonsing_inv_mul _ hq,one_mulVec]

theorem law (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hb : ∀ x, a⁻¹*j x + ∑ y, Step Q a x y ≤ 1) :
    eventual (Step Q a) (a⁻¹ • j) = (-Q)⁻¹ *ᵥ j := by
  apply solve hq ha
  ext x
  have hh := fixed_point (j:=a⁻¹ • j) hp.nn (fun y => mul_nonneg (by positivity) (hj y)) hb x
  exact sub_eq_of_eq_add hh

theorem mass_one (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) :
    eventual (Step Q a) (a⁻¹ • j) = fun _ => 1 := by
  have hb (x) : a⁻¹*j x + ∑ y, Step Q a x y = 1 := by
    rw [←hs,neg_mulVec,Pi.neg_apply,Matrix.mulVec,dotProduct]
    simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,
      mul_one,←mul_sum,Matrix.one_apply]
    simp
  rw [law hq ha hp hj (fun x => (hb x).le),←hs,mulVec_mulVec,nonsing_inv_mul _ hq,one_mulVec]

theorem lost (h : ∀ x, j x + ∑ y,P x y = 1) (n : ℕ) (x : S) :
    byTime P j n x + flux P (fun _ => 1) n x = 1 := by
  induction n generalizing x with
  | zero => simp [byTime,flux]
  | succ n ih =>
    rw [byTime,flux,add_assoc,←sum_add_distrib]
    simp_rw [←mul_add,ih,mul_one]
    exact h x

theorem duration (hq : IsUnit (-Q).det) (ha : 0 < a) (hp : Subkernel (Step Q a))
    (hj : ∀ x, 0 ≤ j x) (hs : (-Q) *ᵥ (fun _ => 1) = j) (x : S) :
    Tendsto (fun n => a⁻¹ * byTime (Step Q a) (fun _ => 1) n x)
      atTop (𝓝 (((-Q)⁻¹ *ᵥ (fun _ => 1)) x)) := by
  have hb (x) : a⁻¹*j x + ∑ y, Step Q a x y = 1 := by
    rw [←hs,neg_mulVec,Pi.neg_apply,Matrix.mulVec,dotProduct]
    simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,
      mul_one,←mul_sum,Matrix.one_apply]
    simp
  have hh (n : ℕ) : a⁻¹ • byTime (Step Q a) (fun _ => 1) n =
      (-Q)⁻¹ *ᵥ byTime (Step Q a) (a⁻¹ • j) n := by
    apply solve hq ha
    rw [mulVec_smul,←smul_sub,flux_start]
    congr 1
    ext y
    exact sub_eq_of_eq_add (lost (j:=a⁻¹ • j) hb n y).symm
  have ht (y : S) := limit (j:=a⁻¹ • j) hp.nn
    (fun z => mul_nonneg (by positivity) (hj z)) (fun z => (hb z).le) y
  simp_rw [mass_one hq ha hp hj hs] at ht
  change Tendsto (fun n => (a⁻¹ • byTime (Step Q a) (fun _ => 1) n) x) _ _
  simp_rw [hh]
  exact tendsto_finset_sum _ (fun y _ => (ht y).const_mul ((-Q)⁻¹ x y))

inductive Via (P : Matrix S S ℝ) (j : S → ℝ) : S → Prop where
  | final (x) (h : 0 < j x) : Via P j x
  | previous (x y) (h : 0 < P x y) (hy : Via P j y) : Via P j x

theorem positive (hp : Subkernel P) (hj : ∀ x, 0 ≤ j x)
    (hb : ∀ x, j x + ∑ y, P x y ≤ 1) (x : S) :
    0 < eventual P j x ↔ Via P j x := by
  have h0 (x) : 0 ≤ eventual P j x := ge_of_tendsto' (limit hp.nn hj hb x)
    fun n => by rw [finite_flux];exact sum_nonneg fun k _ => flux_nonneg hp.nn hj k x
  constructor
  · intro h
    obtain ⟨n,hn⟩ := ((limit hp.nn hj hb x).eventually (lt_mem_nhds h)).exists
    rw [finite_flux] at hn
    obtain ⟨k,hkn,hk⟩ := (sum_pos_iff_of_nonneg (fun i _ => flux_nonneg hp.nn hj i x)).mp hn
    clear hkn hn h
    induction k generalizing x with
    | zero => exact .final x hk
    | succ k ih =>
      rw [flux] at hk
      obtain ⟨y,hy,hy'⟩ := (weighted_pos (hp.nn x) (flux_nonneg hp.nn hj k)).mp hk
      exact .previous x y hy (ih y hy')
  · intro h
    induction h with
    | final x h =>
      rw [fixed_point hp.nn hj hb]
      exact add_pos_of_pos_of_nonneg h (sum_nonneg fun y _ => mul_nonneg (hp.nn _ _) (h0 y))
    | previous x y h _ ih =>
      rw [fixed_point hp.nn hj hb]
      exact add_pos_of_nonneg_of_pos (hj _) ((weighted_pos (hp.nn x) h0).mpr ⟨y,h,ih⟩)

end RenewableSelfRevision.HistoricalInformation
