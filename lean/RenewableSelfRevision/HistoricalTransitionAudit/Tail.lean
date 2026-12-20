import RenewableSelfRevision.HistoricalDynamics.SharedLimit
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Shifts
open Real MeasureTheory ProbabilityTheory Finset Filter HistoricalDynamics.Shared
open scoped ENNReal

def R (m : ℕ → ℝ) :=
  (∑' n, ENNReal.ofReal ((product m n)⁻¹)).toReal

def L (m : ℕ → ℝ) := log (R m)

theorem measurable_R : Measurable R := by
  apply Measurable.ennreal_toReal
  apply Measurable.ennreal_tsum
  intro i
  unfold product
  fun_prop

theorem measured : Measurable L := measurable_R.log

theorem Rsum {m : ℕ → ℝ} (hm : ∀ i, 0 < m i) :
    R m = ∑' i, (product m i)⁻¹ := by
  unfold R
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun i => ENNReal.toReal_ofReal (inv_nonneg.mpr ?_)
  exact prod_nonneg fun _ _ => (hm _).le

theorem regular {m : ℕ → ℝ} (hm : ∀ i, 0 < m i) :
    Summable (fun i => (product m i)⁻¹) ↔ 0<R m := by
  rw [Rsum hm]
  constructor
  · intro h
    exact h.tsum_pos (fun _ => inv_nonneg.mpr (prod_nonneg fun _ _ => (hm _).le))
      0 (by simp [product])
  · intro h
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at h
    exact lt_irrefl _ h

theorem shift {m : ℕ → ℝ} (hm : ∀ i, 0<m i) (k : ℕ) :
    0<R (fun i => m (i+k)) ↔ 0<R m := by
  rw [←regular (fun i => hm (i+k)),←regular hm,←summable_nat_add_iff k
    (f:=fun i => (product m i)⁻¹)]
  have he (n : ℕ) : (product m (n+k))⁻¹ =
      (product m k)⁻¹ * (product (fun i => m (i+k)) n)⁻¹ := by
    unfold product
    rw [Nat.add_comm n k,prod_range_add,mul_inv]
    simp_rw [Nat.add_comm k]
  simp_rw [he]
  exact (summable_mul_left_iff (inv_ne_zero (prod_pos (fun _ _ => hm _)).ne')).symm

theorem recurse {m : ℕ → ℝ} (hm : ∀ i, 0<m i) (h : 0<R m) :
    R m=1+R (fun i => m (i+1))/m 0 := by
  have hs := (regular hm).2 h
  have ht := (regular (fun i => hm (i+1))).2 ((shift hm 1).2 h)
  rw [Rsum hm,hs.tsum_eq_zero_add,Rsum (fun i => hm (i+1)),div_eq_inv_mul,←ht.tsum_mul_left]
  congr 1
  · simp [product]
  · refine tsum_congr fun i => ?_
    unfold product
    rw [prod_range_succ',mul_inv,mul_comm]

theorem lower {m : ℕ → ℝ} (hm : ∀ i, 0<m i) (h : 0<R m) : 1≤R m := by
  rw [recurse hm h]
  exact le_add_of_nonneg_right (div_pos ((shift hm 1).2 h) (hm _)).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (m : ℕ → Ω → ℝ) (hp : ∀ ω i, 0<m i ω) (me : ∀ i,Measurable (m i))

def seq (m : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : ℕ) := m (i+n) ω

include hp me in
omit [IsProbabilityMeasure μ] in
theorem zeroOne (hi : iIndepFun m μ) :
    μ {ω | 0<R (seq m 0 ω)}=0 ∨ μ {ω | 0<R (seq m 0 ω)}=1 := by
  let s := fun i => MeasurableSpace.comap (m i) inferInstance
  apply measure_zero_or_one_of_measurableSet_limsup_atTop (s:=s)
    (fun i => (me i).comap_le) hi
  rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
  intro n
  have he : {ω | 0<R (seq m 0 ω)}={ω | 0<R (seq m n ω)} := by
    ext ω
    exact (shift (hp ω) n).symm
  rw [he]
  let f := ⨆ i, ⨆ (_ : i≥n), s i
  have hm : Measurable[f] (seq m n) := by
    apply measurable_pi_iff.2
    exact fun i => Measurable.of_comap_le
      (le_iSup₂_of_le (i+n) (by omega : i+n≥n) (le_refl (s (i+n))))
  exact measurableSet_lt measurable_const (measurable_R.comp hm)

include me in
theorem identical (hi : iIndepFun m μ) (hd : ∀ i,IdentDistrib (m i) (m 0) μ μ) :
    IdentDistrib (seq m 0) (seq m 1) μ μ := by
  have hs (n : ℕ) : Measurable (seq m n) := measurable_pi_iff.2 fun _ => me _
  refine ⟨(hs 0).aemeasurable,(hs 1).aemeasurable,?_⟩
  haveI : IsProbabilityMeasure (μ.map (m 0)) := Measure.isProbabilityMeasure_map (me _).aemeasurable
  have h (n : ℕ) : μ.map (seq m n) = Measure.infinitePi (fun _ : ℕ => μ.map (m 0)) := by
    have hu : iIndepFun (fun i => m (i+n)) μ := hi.precomp (fun _ _ h => Nat.add_right_cancel h)
    have hw := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => me (i+n))).1 hu
    simp_rw [(hd _).map_eq] at hw
    exact hw
  rw [h 0,h 1]

end RenewableSelfRevision.HistoricalTransitionAudit.Shifts
