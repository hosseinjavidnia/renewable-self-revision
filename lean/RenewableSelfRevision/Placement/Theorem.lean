import RenewableSelfRevision.Placement.Independent

/-! Exact finite factors and the macroscopic counterfactual. -/
noncomputable section
namespace RenewableSelfRevision.Placement
open Line Finset Filter Real Topology
open scoped Classical

theorem finite_comparison {B m : ℕ} (hm : m < B) :
    (∀ n, pReady B m false n = pReady B m true n) ∧
    (∀ j, (∀ n, 0 < pReady B m j n) ∧ Tendsto (logRate (pReady B m j)) atTop
      (𝓝 (log (r (B-m) * r B)))) ∧
    Ordered (pJoint B m false) (d (B-m)*r B) ∧ Ordered (pJoint B m true) (d B*r (B-m)) :=
  ⟨identical hm.le,readiness hm.le,finite hm⟩

theorem comparison (m : ℕ → ℕ) {α : ℝ} (ha : α < 1)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 α)) :
    (∀ᶠ n in atTop, m n < n) ∧
    Tendsto (fun n : ℕ => loss n (r (n-m n)*r n)) atTop (𝓝 (coeff * ((1-α)⁻¹^2+1))) ∧
    Tendsto (fun n : ℕ => loss n (d (n-m n)*r n)) atTop (𝓝 (coeff * (4*(1-α)⁻¹^2+1))) ∧
    Tendsto (fun n : ℕ => loss n (d n*r (n-m n))) atTop (𝓝 (coeff * (4+(1-α)⁻¹^2))) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity)).symm
  exact ⟨admissible (N:=id) tendsto_natCast_atTop_atTop hn hm ha,
    table (N:=id) tendsto_natCast_atTop_atTop hn hm ha⟩

theorem equal_width {B : ℕ} (hb : 0 < B) :
    Ordered (pPair B false) (d B ^ 2) ∧ Ordered (pPair B true) (r B ^ 2) ∧
    Tendsto (fun n : ℕ => loss n (d n ^ 2)) atTop (𝓝 (π^2)) ∧
    Tendsto (fun n : ℕ => loss n (r n ^ 2)) atTop (𝓝 (π^2/4)) := by
  refine ⟨sum_factor hb,difference_factor B,?_,?_⟩
  · have hh := fixed_cost.const_mul 2
    rw [show 2*(4*coeff)=π^2 by unfold coeff; ring] at hh
    refine hh.congr fun n => ?_
    rw [loss,loss,log_pow]
    norm_num
    ring
  have hh := free_cost.const_mul 2
  rw [show 2*coeff=π^2/4 by unfold coeff; ring] at hh
  refine hh.congr fun n => ?_
  rw [loss,loss,log_pow]
  norm_num
  ring
















end RenewableSelfRevision.Placement
