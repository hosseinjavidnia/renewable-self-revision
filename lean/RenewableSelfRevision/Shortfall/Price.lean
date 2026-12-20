import RenewableSelfRevision.Coefficient.BlockTilt

/-! A scalar lower threshold uses a nonnegative price.
The unused positive mean at zero price is retained in the physical sum. -/
noncomputable section
namespace RenewableSelfRevision.Shortfall
open Coefficient Set Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] (q H : ι → ℝ) {R m : ℝ}

theorem scalar_inner (x y : ℝ) : ⟪x,y⟫ = x*y := by
  rw [real_inner_comm]
  rfl

def slope (z : ℝ) := ∑ i, (q i * Real.exp ⟪z,H i⟫) • H i

theorem zero_slope_nonneg (hR : 0 < R) (h : IsMinOn (blockMass q H) (Icc 0 R) 0) :
    0 ≤ slope q H 0 := by
  have hd : HasDerivAt (blockMass q H) (slope q H 0) 0 := by
    simpa only [smul_eq_mul,mul_one,zero_add,scalar_inner,one_mul,slope] using
      blockMass_derivative q H 0 1
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (h (show t ∈ Icc 0 R from
    ⟨ht.1.le,ht.2.le⟩)))

theorem price_exists (hR : 0 < R) (hr : blockMass q H 0 < blockMass q H R) :
    ∃ z ∈ Ico 0 R, IsMinOn (blockMass q H) (Icc 0 R) z ∧
        0 ≤ slope q H z ∧ z * slope q H z = 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hR.le⟩
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h₀⟩
    (blockMass_continuous q H).continuousOn
  have hz' : z < R := lt_of_le_of_ne hz.2 fun he => hr.not_ge (he ▸ hmin h₀)
  refine ⟨z,⟨hz.1,hz'⟩,hmin,?_⟩
  rcases eq_or_lt_of_le hz.1 with h|h
  · subst z
    exact ⟨zero_slope_nonneg q H hR hmin,zero_mul _⟩
  have he : slope q H z = 0 :=
    zero_weighted_mark_of_local_min q H z (hmin.isLocalMin (Icc_mem_nhds h hz'))
  rw [he,mul_zero]
  exact ⟨le_rfl,rfl⟩


def repeatedMass (q : ι → ℝ) (H : ι → ℝ) (μ L : ℝ) (k : ℕ) :=
  windowMass (fun _ _ => ()) (fun _ => q) (fun _ i => H i - μ) L k () 0

theorem control_exists (hq : ∀ i, 0 ≤ q i) (hR : 0 < R) (hm : 0 < m)
    (hl : ∀ z ∈ Icc 0 R, m ≤ blockMass q H z)
    (hr : blockMass q H 0 < blockMass q H R) :
    ∃ (μ C : ℝ), 0 ≤ μ ∧ Nonempty (CenteredControl (fun _ _ => ())
      (fun _ => q) (fun _ i => H i - μ) m C) := by
  obtain ⟨z,hz,_,hd,he⟩ := price_exists q H hR hr
  let Z := blockMass q H z
  have hz' : m ≤ Z := hl z ⟨hz.1,hz.2.le⟩
  have hp := hm.trans_le hz'
  let p := fun i => Z⁻¹*(q i*Real.exp ⟪z,H i⟫)
  let μ := Z⁻¹ * slope q H z
  have hμ : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hp.le) hd
  have hμ' : z*μ = 0 := by unfold μ; rw [mul_left_comm, he, mul_zero]
  have hw (i) : p i*Z = q i*Real.exp ⟪z,H i⟫ := by
    unfold p
    rw [mul_comm _ Z,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hn : ∀ i, 0 ≤ p i := fun i => mul_nonneg (inv_nonneg.mpr hp.le)
    (mul_nonneg (hq i) (Real.exp_pos _).le)
  have ht : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  let C := ∑ i, p i*(‖H i-μ‖^2 + ⟪z,H i-μ⟫^2)
  refine ⟨μ,C,hμ,⟨fun _ => p,fun _ => z,fun _ => hq,fun _ => hn,fun _ => ht,
    fun _ => ?_,fun _ => le_rfl,fun _ i => ?_⟩⟩
  · simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ht,one_smul]
    apply sub_eq_zero.mpr
    simp only [p,μ,slope,smul_eq_mul,Finset.mul_sum,mul_assoc]
  · have hh := (mul_le_mul_of_nonneg_left hz' (hn i)).trans_eq (hw i)
    simpa only [scalar_inner,mul_sub,hμ',sub_zero] using hh

theorem repeated_lower (hq : ∀ i, 0 ≤ q i) (hR : 0 < R) (hm : 0 < m)
    (hl : ∀ z ∈ Icc 0 R, m ≤ blockMass q H z)
    (hr : blockMass q H 0 < blockMass q H R) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      (m * Real.exp (-η)) ^ k / 2 ≤ repeatedMass q H μ (k*η) k := by
  obtain ⟨μ,_,hμ,⟨D⟩⟩ := control_exists q H hq hR hm hl hr
  refine ⟨μ,hμ,fun η hη => ?_⟩
  filter_upwards [D.eventually_window_lower hm.le hη] with k hk
  exact hk ()

end RenewableSelfRevision.Shortfall

