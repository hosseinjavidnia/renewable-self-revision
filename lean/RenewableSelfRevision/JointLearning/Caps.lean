import RenewableSelfRevision.JointLearning.Favorable
import RenewableSelfRevision.JointLearning.Policy

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]
    {τ α δ n : ℝ}

theorem too_short {k N : ℕ} (hk : 0 < k) (hN : k ≤ N)
    (hα : 0 < α) (he : α ≤ exp (-2*(N:ℝ))) :
    1 < rad α k := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : (0:ℝ) < k := by linarith
  have hle : (k:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 2*k < log (π^2*(k:ℝ)^2/(6*α)) := by
    rw [lt_log_iff_exp_lt (by positivity),lt_div_iff₀ (by positivity)]
    have hb : exp (2*k)*α ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
      rw [←exp_add,exp_le_one_iff]
      linarith
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ (k:ℝ)^2 by nlinarith) (sq_nonneg π)
    nlinarith [Real.pi_gt_three]
  unfold rad
  rw [lt_sqrt (by norm_num : (0:ℝ) ≤ 1),one_pow,one_lt_div (by positivity)]
  exact h₁

theorem insufficient {N : ℕ} {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) {r : ℝ} (hr : r ≤ 1)
    (hα : 0 < α) (he : α ≤ exp (-2*(N:ℝ))) :
    ¬ ∃ i ∈ Set.Icc 1 N, y i+rad α i ≤ r := by
  rintro ⟨i,hi,h⟩
  linarith [too_short hi.1 hi.2 hα he,hy i]

theorem independent_caps {p : ℝ} (δ α : ℝ) :
    ∃ (N : ℕ) (η : ℝ), 0 < N ∧
      32/(3*δ^2)*(log (2/α)+log (1/p)) ≤ N ∧ η ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ y : ℕ → ℝ, (∀ i, 0 ≤ y i) → ∀ r ≤ (1:ℝ),
        ¬ ∃ i ∈ Set.Icc 1 N, y i+rad η i ≤ r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (0:ℝ) (32/(3*δ^2)*(log (2/α)+log (1/p))))
  have hi := (max_lt_iff.mp hN).1
  refine ⟨N,exp (-2*(N:ℝ)),by exact_mod_cast hi,(max_lt_iff.mp hN).2.le,
    ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩,?_⟩
  exact fun _ hy _ hr => insufficient hy hr (exp_pos _) le_rfl

theorem long_enough {L H a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : 0 < b)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hl : L < H) (hh : 0 < H) :
    let r := ((1-H)+(1-L))/2
    ∀ᶠ k : ℕ in atTop, ∀ e f : ℝ,
      |e-H| ≤ radius δ k → |f-(1-H)| ≤ radius δ k →
      0 < e-radius a k ∧ f + rad b k < r := by
  intro r
  have he := ((radius_tends hδ.1 hδ.2).add (radius_tends ha.1 ha.2)).eventually
    (gt_mem_nhds (by linarith : 0+0 < H))
  have hf := ((radius_tends hδ.1 hδ.2).add (rad_zero hb)).eventually
    (gt_mem_nhds (by unfold r;linarith : 0+0 < r-(1-H)))
  filter_upwards [he,hf] with k hk h
  intro e f h₁ h₂
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]



theorem blocks_handoff {N : ℕ} (hα : 0 < α) (he : α ≤ exp (-2*(N:ℝ)))
    (y : ℕ → Ω → ℝ) (hy : ∀ i ω, 0 ≤ y i ω) {r : ℝ} (hr : r ≤ 1)
    {complete stay : Set Ω}
    (h : ∀ ω ∈ complete, ω ∈ stay ∨ ∃ i ∈ Set.Icc 1 N, y i ω + rad α i ≤ r) :
    μ.real complete ≤ μ.real stay := by
  refine measureReal_mono ?_
  intro ω hω
  exact (h ω hω).resolve_right (insufficient (fun i => hy i ω) hr hα he)


end RenewableSelfRevision.JointLearning
