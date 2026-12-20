import RenewableSelfRevision.Commit.District
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open RenewableSelfRevision.Latches NormedSpace
namespace Wind

def deployed (R : Design) (x : Rates) (δ : ℝ) (n : ℕ) :=
  live x ∧ (full R.z x).passes ∧
  ∃ D : Instruments, matchesRates D R x ∧
    (∀ i, (D.axis i).S = bed.State) ∧ (∀ i, (D.focus i).S = Bool) ∧
    (∀ i, (D.challenge i).S = Bool) ∧ exercised R D δ n ∧
    Installed (x 0) (x 5) (primary R.z x) R D δ n

theorem protected_rate (x : Rates) (v : V) :
    let a := pair (x 2) (x 3)
    ∀ C H t, behaviour C H t (a+P v) = behaviour C H t a := by
  intro a C H t
  simp [behaviour]

theorem joint_handoff {z : ℚ} (hz : z ∈ Ioc (0:ℚ) 1) (ha : δ ∈ Ioc (0:ℝ) 1)
    (hm : 27*δ < 1) :
    ∀ᶠ k : ℕ in atTop, let d := 1/(k:ℝ)
    ∃ (R : Design) (U : Set Rates), R.z = z ∧ IsOpen U ∧ center k d ∈ U ∧
      Test R d (primary R.z (center k d)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ U, deployed R x δ n := by
  have hz' : (0:ℝ) < z := by exact_mod_cast hz.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Trial.attainable hz'),
    tendsto_natCast_atTop_atTop.eventually (Trial.sufficient 10 hz')] with k hk hc
  intro d
  have hh : (1:ℝ) < k := hk.1
  have hk₀ : (0:ℝ) < k := by linarith
  have hd : d ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr hk₀,(div_lt_one hk₀).mpr hh⟩
  have hu : Trial.Admissible (primary z (center k d)) :=
    Trial.admissible hk₀ hd.1 (by change (0:ℝ) < 50;norm_num) (by change (0:ℝ) < 5;norm_num) zero_lt_one hd.1 hz'
  have hg : Anchor.upright (Real.exp (-(d*2))) :=
    ⟨hk.2.1,(Trial.laplace (mul_nonneg hd.1.le (by norm_num : (0:ℝ) ≤ 2))).2⟩
  have hp : (primary z (center k d)).passes := hk.2.2
  obtain ⟨R,hr,h,hn⟩ := certificate z hd hp hu ha
  have hs : (full R.z (center k d)).passes := by rw [hr];exact hc
  have ht : R.z ∈ Ioc (0:ℚ) 1 := hr.symm ▸ hz
  rw [←hr] at h hu hp
  obtain ⟨U,hu',hv,hw⟩ := mem_nhds_iff.mp (neighborhood hk₀ hd.1 ht.1 h hs)
  refine ⟨R,U,hr,hv,hw,h,?_⟩
  filter_upwards [hn,eventually_gt_atTop 0] with n hf hn'
  intro x hx
  have hl : localLaw R k d x := hu' hx
  obtain ⟨D,hD,h₁,h₂,h₃⟩ := realize ht.1 h hl
  exact ⟨hl.1,hl.2.2.2.1,D,hD,h₁,h₂,h₃,execute hl hD ht h hp hu hg ha hm hn' hf⟩

end Wind
end Integrated
end RenewableSelfRevision.Commit
