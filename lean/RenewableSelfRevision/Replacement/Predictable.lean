import RenewableSelfRevision.Replacement.Intensity

noncomputable section
namespace RenewableSelfRevision.Replacement
open Filter MeasureTheory Real Set
open scoped Classical
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r p T d : ℝ} {m : ℕ}

theorem perfect {n : ℕ} (hm : 0 < m) : tail n m 0 = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · simp [Report.mass,zero_pow (hm.trans_le h).ne']
  rfl

/-- N contains the histories with no qualifying entry by u, including
unsuccessful terminations. R is the stopped attempt intensity and f
the conditional chance of entry given the fresh error set. -/
def hazard (p : ℝ) (R : ℝ → Ω → ℝ) (f : ℝ → Ω → Finset ι → ℝ)
    (u : ℝ) (w : Ω) :=
  R u w * ∑ s ∈ Finset.univ.powerset, productMass p s * f u w s

structure Process (μ : Measure Ω) (T r p : ℝ) (m : ℕ) (ι : Type*) [Fintype ι] where
  N : ℝ → Set Ω
  R : ℝ → Ω → ℝ
  f : ℝ → Ω → Finset ι → ℝ
  initial : N 0 = univ
  nesting : AntitoneOn N (Icc 0 T)
  seen : ∀ u ∈ Icc 0 T, MeasurableSet (N u)
  cap : ∀ u ∈ Icc 0 T, ∀ᵐ w ∂μ, R u w ∈ Icc 0 r ∧ (w ∉ N u → R u w = 0)
  kernel : ∀ u ∈ Icc 0 T, ∀ᵐ w ∂μ, ∀ s, f u w s ∈ Icc (0:ℝ) 1 ∧ (0 < f u w s → m ≤ s.card)
  finite : ∀ u ∈ Icc 0 T, Integrable (hazard p R f u) μ
  finite_time : IntervalIntegrable (fun u => ∫ w, hazard p R f u w ∂μ) volume 0 T
  compensate : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    μ.real (N s) - μ.real (N t) = ∫ u in s..t, (∫ w, hazard p R f u w ∂μ)

namespace Process
variable (P : Process μ T r p m ι)

theorem at_time (hp : p ∈ Icc (0:ℝ) 1) {u : ℝ} (hu : u ∈ Icc 0 T) :
    (∫ w, hazard p P.R P.f u w ∂μ) ≤ μ.real (P.N u) * (r*tail (Fintype.card ι) m p) := by
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator (P.seen u hu)]
  apply integral_mono_ae (P.finite u hu) ((integrable_const _).indicator (P.seen u hu))
  filter_upwards [P.cap u hu,P.kernel u hu] with w hw hf
  by_cases h : w ∈ P.N u
  · rw [indicator_of_mem h,hazard]
    exact (mul_le_mul_of_nonneg_left (event hp (P.f u w) (fun s => (hf s).1)
      (fun s => (hf s).2)) hw.1.1).trans
      (mul_le_mul_of_nonneg_right hw.1.2 (tail_bounds hp).1)
  rw [indicator_of_notMem h,hazard,hw.2 h,zero_mul]

def cdf (u : ℝ) := 1 - μ.real (P.N u)

theorem monotone : MonotoneOn P.cdf (Icc 0 T) := by
  intro s hs t ht hst
  exact sub_le_sub_left (measureReal_mono (P.nesting hs ht hst)) _

theorem increments (hr : 0 ≤ r) (hp : p ∈ Icc (0:ℝ) 1) (s t : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    P.cdf t - P.cdf s ≤ r * tail (Fintype.card ι) m p * (t-s)*(1-P.cdf s) := by
  let k := r*tail (Fintype.card ι) m p
  have hk : 0 ≤ k := mul_nonneg hr (tail_bounds hp).1
  have h := P.finite_time.mono_set (c:=s) (d:=t) (by
    rw [uIcc_of_le hst,uIcc_of_le (hs.trans (hst.trans ht))]
    exact Icc_subset_Icc hs ht)
  have he := intervalIntegral.integral_mono_on hst h
    (intervalIntegrable_const (c:=μ.real (P.N s)*k)) (fun u hu => by
      have hu' : u ∈ Icc 0 T := ⟨hs.trans hu.1,hu.2.trans ht⟩
      exact (P.at_time hp hu').trans
        (mul_le_mul_of_nonneg_right
          (measureReal_mono (P.nesting ⟨hs,hst.trans ht⟩ hu' hu.1)) hk))
  rw [←P.compensate s t hs hst ht,intervalIntegral.integral_const,smul_eq_mul] at he
  unfold cdf
  unfold k at he
  linarith

theorem upper (hr : 0 ≤ r) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T) :
    let k := r*tail (Fintype.card ι) m p
    paid T d P.cdf ≤ k/(k+d)*(1-exp (-((k+d)*T))) :=
  bottleneck hr hd hp hT (by simp [cdf,P.initial]) P.monotone (P.increments hr hp)

end Process
end RenewableSelfRevision.Replacement
