import RenewableSelfRevision.Commit.Pair
import RenewableSelfRevision.JointLearning.Validation
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Predictor
namespace Anchor
variable {C x h e r : ℝ}
open Query RenewableSelfRevision.JointLearning

def allowed (y : Query → ℚ) (h e r : ℚ) :=
  0 < y mean-r ∧ 1-y confirm+r < 1/4 ∧ e < reading y h

theorem license (hc : upright C) {δ : ℝ} (ha : δ ∈ Ioc (0:ℝ) 1) :
    ∃ h e r : ℚ, (h:ℝ) ∈ Ioc (0:ℝ) (1/2) ∧ 0 < e ∧ 0 < r ∧
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop,
      1/(q:ℝ)+radius δ n < r ∧ 1/(q:ℝ)+rad δ n < r ∧
      ∀ x : Data (apparatus hc h) n, covered (apparatus hc h) δ x →
        let y := Axis.record (apparatus hc h) q x
        allowed y h e r ∧ |(reading y h:ℝ)-deriv (margin C) 0| ≤ e := by
  obtain ⟨h,e,r,hh,he,hr,hr',hh'⟩ := positive_design
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨q,hq⟩ := exists_nat_gt (2/(r:ℝ))
  have hq' := (show 0 < 2/(r:ℝ) by positivity).trans hq
  have hf : 1/(q:ℝ) < r/2 := (div_lt_iff₀ hq').mpr
    (by linarith [(div_lt_iff₀ hr₀).mp hq])
  have hq₀ : 0 < q := by exact_mod_cast hq'
  refine ⟨h,e,r,hh,he,hr,q,hq₀,?_⟩
  filter_upwards [(radius_tends ha.1 ha.2).eventually (gt_mem_nhds (half_pos hr₀)),
    (rad_zero ha.1).eventually (gt_mem_nhds (half_pos hr₀))] with n hn hv
  have ha' : 1/(q:ℝ)+radius δ n < r := by linarith
  refine ⟨ha',by linarith,?_⟩
  intro x hx y
  have hy (i : Query) : |(y i:ℝ)-intact C (perturb h i)| ≤ r := by
    have hu := Axis.stored _ hq₀ x hx i
    rw [sense] at hu
    exact hu.trans ha'.le
  obtain ⟨hm,hk⟩ := hh' C hc y hy
  have ha₁ : |(y mean:ℝ)-intact C 0| ≤ r := hy mean
  have ha₂ : |(y confirm:ℝ)-intact C 0| ≤ r := hy confirm
  have hm' := basal hc
  refine ⟨⟨?_,?_,hk⟩,hm⟩
  · exact_mod_cast (show 0 < (y mean:ℝ)-r by linarith [(abs_le.mp ha₁).1])
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  linarith [(abs_le.mp ha₂).1]

end Anchor
end RenewableSelfRevision.Commit
