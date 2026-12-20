import RenewableSelfRevision.Contract.Obstruction
import RenewableSelfRevision.Perron.Loss

/-! The two alternatives for the original unnormalized history masses. -/
noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

namespace Model
variable (M : Model Q I) {i j : S} {a : A} {x y : I → ℝ} {w : List A} {B : ℝ}
open Perron Perron.Block Real

variable [Fintype S] [Nonempty S]

omit [Nonempty S] in
theorem probability_one (h : M.passes) (hB : M.radius ≤ B) (i : S) (n : ℕ) :
    Q.probability n i (M.accepted B i (full B)) = 1 := by
  refine (Q.expect_congr (g:=fun _ => (1:ℝ)) ?_).trans (Q.expect_const ..)
  intro w _ hw
  exact if_pos (M.all_words h hB hw)

theorem normalized_gap (h : ¬ M.passes) :
    ∃ r : ℝ, r < 1 ∧ ∀ B : ℝ, 0 ≤ B → ∀ i,
      factor (fun n => Q.probability n i (M.accepted B i (full B))) ≤ r := by
  obtain ⟨r,hr,hc⟩ := M.decay h
  refine ⟨exp (-r),exp_lt_one_iff.mpr (neg_lt_zero.mpr hr),fun B hB i => ?_⟩
  obtain ⟨C,hC,hh⟩ := hc B hB
  apply factor_le hC (exp_pos _).le (fun _ => probability_nonneg ..)
  intro n
  rw [← exp_nat_mul,mul_comm (n:ℝ)]
  exact hh n i

end Model

open Perron Perron.Block Real

variable [Fintype S] [Nonempty S] (P : Block S A) (M : Model P.eigen.law I)

def survival (B : ℝ) (i : S) := P.mass i (M.accepted B i (Model.full B))

theorem unrestricted (B : ℝ) (i : S) :
    factor (survival P M B i) ≤ P.eigen.root := by
  have hd := zero_lt_one.trans_le P.distortion_ge
  apply factor_le hd P.eigen.pos.le (P.mass_nn i _)
  intro n
  have hh := (P.mass_shadow P.eigen.law (i:=i) (z:=i) (fun _ => rfl) (M.accepted B i (Model.full B)) n).2
  exact (div_le_iff₀ (pow_pos P.eigen.pos n)).mp
    (hh.trans (mul_le_of_le_one_right hd.le (probability_le_one ..)))

theorem saturation (h : M.passes) {B : ℝ} (hB : M.radius ≤ B) (i : S) :
    factor (survival P M B i) = P.eigen.root := by
  have hd := zero_lt_one.trans_le P.distortion_ge
  refine le_antisymm (unrestricted P M B i) ?_
  apply (factor_bounds (inv_pos.mpr hd) hd P.eigen.pos.le P.eigen.pos.le ?_).1
  intro n
  have hh := P.mass_shadow P.eigen.law (i:=i) (z:=i) (fun _ => rfl) (M.accepted B i (Model.full B)) n
  rwa [M.probability_one h hB,mul_one,mul_one,le_div_iff₀ (pow_pos P.eigen.pos n),
    div_le_iff₀ (pow_pos P.eigen.pos n)] at hh

theorem perpetual_gap (h : ¬ M.passes) :
    ∃ ρ : ℝ, ρ < P.eigen.root ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ i, factor (survival P M B i) ≤ ρ := by
  obtain ⟨r,hr,hc⟩ := M.decay h
  have hd := zero_lt_one.trans_le P.distortion_ge
  refine ⟨exp (-r)*P.eigen.root,mul_lt_of_lt_one_left P.eigen.pos
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)),fun B hB i => ?_⟩
  obtain ⟨C,hC,hh⟩ := hc B hB
  apply factor_le (mul_pos hd hC) (mul_pos (exp_pos _) P.eigen.pos).le (P.mass_nn i _)
  intro n
  have he := (P.mass_shadow P.eigen.law (i:=i) (z:=i) (fun _ => rfl) (M.accepted B i (Model.full B)) n).2
  rw [mul_pow,←exp_nat_mul,mul_comm (n:ℝ),← mul_assoc,mul_assoc P.distortion]
  exact (div_le_iff₀ (pow_pos P.eigen.pos n)).mp
    (he.trans (mul_le_mul_of_nonneg_left (hh n i) hd.le))

theorem criterion (i : S) :
    IsLUB ((fun B => factor (survival P M B i)) '' Ici 0) P.eigen.root ↔ M.passes := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨r,hr,hu⟩ := perpetual_gap P M hf
    exact hr.not_ge (h.2 (by
      rintro _ ⟨B,hB,rfl⟩
      exact hu B hB i))
  · intro h
    constructor
    · rintro _ ⟨B,_,rfl⟩
      exact unrestricted P M B i
    · intro r hr
      exact (saturation P M h le_rfl i).symm.trans_le (hr ⟨M.radius,M.radius_pos.le,rfl⟩)




theorem tilt_support (Y : S → A → ℝ) (t : ℝ) (i : S) (a : A) :
    0 < (P.tilt Y t).eigen.law.p i a ↔ 0 < P.eigen.law.p i a := by
  rw [Perron.Block.Eigen.law,Perron.Block.Eigen.law,
    Perron.Block.Eigen.q_pos,Perron.Block.Eigen.q_pos]
  exact mul_pos_iff_of_pos_right (exp_pos _)

def reprice (Y : S → A → ℝ) (t : ℝ) : Model (P.tilt Y t).eigen.law I where
  update := M.update
  guard := M.guard
  k := M.k
  nn := M.nn
  strict := M.strict
  positive i a h := M.positive i a ((tilt_support P Y t i a).mp h)
  mono i a h := M.mono i a ((tilt_support P Y t i a).mp h)
  contract i a h := M.contract i a ((tilt_support P Y t i a).mp h)
  closed i a h := M.closed i a ((tilt_support P Y t i a).mp h)
  upper i a h := M.upper i a ((tilt_support P Y t i a).mp h)

theorem reprice_attractor (Y : S → A → ℝ) (t : ℝ) :
    (reprice P M Y t).attractor = M.attractor := by
  symm
  apply (reprice P M Y t).fixed_unique
  refine ⟨M.fixed.nn,M.fixed.ne,M.fixed.compact,?_⟩
  intro j x
  simp only [tilt_support]
  exact M.attractor_eq j x

theorem reprice_passes (Y : S → A → ℝ) (t : ℝ) : (reprice P M Y t).passes ↔ M.passes := by
  simp only [Model.passes,reprice_attractor,tilt_support]
  rfl

theorem tilt_criterion (Y : S → A → ℝ) (t : ℝ) (i : S) :
    IsLUB ((fun B => factor (survival (P.tilt Y t) (reprice P M Y t) B i)) '' Ici 0)
      (P.tilt Y t).eigen.root ↔ M.passes :=
  (criterion _ _ i).trans (reprice_passes P M Y t)

theorem tilt_normalized_gap (Y : S → A → ℝ) (t : ℝ) (h : ¬ M.passes) :
    ∃ r : ℝ, r < 1 ∧ ∀ B : ℝ, 0 ≤ B → ∀ i, factor (fun n =>
      (P.tilt Y t).eigen.law.probability n i
        ((reprice P M Y t).accepted B i (Model.full B))) ≤ r :=
  (reprice P M Y t).normalized_gap ((reprice_passes P M Y t).not.mpr h)

end RenewableSelfRevision.Contract

