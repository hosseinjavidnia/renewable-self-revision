import RenewableSelfRevision.Transport.Surplus

/-! Capacity criterion reduced to a lower estimate in the critical case. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Reserve Filter Finset Perron Perron.Block Real
open scoped Classical Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (P : Block S A) (R : Routes P.eigen.law V) (o : S)

def criticalLower : Prop :=
  ∃ C : ℝ, ∀ᶠ B in atTop, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    c * exp (-(C/B^2)*n) ≤
      (R.lifted o).probability n (R.start o)
        (Perron.paid (R.lifted o) (R.lists o) B (R.start o) 0)

def shadow (B : ℝ) (n : ℕ) :=
  (R.lifted o).probability n (R.start o)
    (Perron.paid (R.lifted o) (R.lists o) B (R.start o) 0)

theorem physical_transfer (h : R.Cut) :
    ∀ᶠ B in atTop, ∀ n, P.distortion⁻¹ * shadow P R o B n ≤
      survival P R o B n / P.eigen.root^n ∧
      survival P R o B n / P.eigen.root^n ≤ P.distortion * shadow P R o B n := by
  filter_upwards [physical_mass P R o h] with B he
  rw [he]
  exact fun n => P.mass_shadow (R.lifted o) (i := o) (z := R.start o)
    (R.weight_start o) _ n

theorem approach_of_lower (h : R.Cut) (hl : criticalLower P R o) :
    Tendsto (fun B => factor (survival P R o B)) atTop (𝓝 P.eigen.root) := by
  obtain ⟨C,hC⟩ := hl
  have ht : Tendsto (fun B : ℝ => C/B^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  apply approach_of_loss P R o ht
  filter_upwards [hC,physical_transfer P R o h] with B hb hh
  obtain ⟨c,hc,hl⟩ := hb
  have hd : 0 < P.distortion := zero_lt_one.trans_le P.distortion_ge
  have hu (n : ℕ) : P.distortion⁻¹ * c * exp (-(C/B^2)*n) ≤
      survival P R o B n / P.eigen.root^n ∧
      survival P R o B n / P.eigen.root^n ≤ P.distortion * exp (-(0:ℝ)*n) := by
    rw [mul_assoc,neg_zero,zero_mul,exp_zero,mul_one]
    exact ⟨(mul_le_mul_of_nonneg_left (hl n) (inv_nonneg.mpr hd.le)).trans (hh n).1,
      (hh n).2.trans (mul_le_of_le_one_right hd.le (probability_le_one _ _ _ _))⟩
  have hv := loss_bounds P.eigen.pos (mul_pos (inv_pos.mpr hd) hc) hd hu
  exact ⟨hv.1,hv.2.2⟩

theorem approach_of_critical_lower (h : Passing P R o)
    (hl : Critical P R o → criticalLower P R o) :
    Tendsto (fun B => factor (survival P R o B)) atTop (𝓝 P.eigen.root) := by
  by_cases hc : Critical P R o
  · exact approach_of_lower P R o h.1 (hl hc)
  · exact approach_noncritical P R o h hc

theorem criterion_of_critical_lower
    (hl : Passing P R o → Critical P R o → criticalLower P R o) :
    IsLUB ((fun B => factor (survival P R o B)) '' Set.Ici 0) P.eigen.root ↔ Passing P R o := by
  constructor
  · intro hm
    by_contra hf
    obtain ⟨r,_,hr,hg⟩ := uniform_loss P R o hf
    have hu : P.eigen.root ≤ r*P.eigen.root := by
      apply hm.2
      rintro _ ⟨B,hB,rfl⟩
      exact (div_le_iff₀ P.eigen.pos).mp (hg B hB)
    exact (mul_lt_of_lt_one_left P.eigen.pos hr).not_ge hu
  · intro h
    constructor
    · rintro _ ⟨B,_,rfl⟩
      exact factor_upper P R o B
    · intro a ha
      apply le_of_tendsto (approach_of_critical_lower P R o h (hl h))
      filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
      exact ha ⟨B,hB,rfl⟩

end RenewableSelfRevision.Transport
