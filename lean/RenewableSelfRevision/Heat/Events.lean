import RenewableSelfRevision.Heat.Signs

/-! Compact-window tests with arbitrary width and initial deficit. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener Service MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : E →L[ℝ] (Unit → ℝ)) {τ x b : ℝ}

def cap (τ x b : ℝ) :=
  {u : C(Time τ,E) | ∀ t, reflectionAt (fun _ => x) (project R τ u) t () ≤ b}

def loose (τ x b : ℝ) :=
  {u : C(Time τ,E) | ∃ c : ℝ, c < b ∧ u ∈ cap R τ x c}

theorem cap_closed (τ x b : ℝ) : IsClosed (cap R τ x b) := by
  rw [cap,Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_le
    ((reflection_lipschitz (fun _ : Unit => x) t ()).continuous.comp
      (project_continuous R τ)) continuous_const

theorem loose_open (τ x b : ℝ) : IsOpen (loose R τ x b) := by
  let G := {v : C(Time τ,Unit → ℝ) | ∃ c : ℝ, c < b ∧ ∀ t,
    reflectionAt (fun _ => x) v t () ≤ c}
  suffices IsOpen G from this.preimage (project_continuous R τ)
  apply Metric.isOpen_iff.mpr
  rintro v ⟨c,hc,h⟩
  refine ⟨(b-c)/4,by linarith,?_⟩
  intro u hu
  rw [Metric.mem_ball] at hu
  refine ⟨(b+c)/2,by linarith,fun t => ?_⟩
  have he := (reflection_lipschitz (fun _ : Unit => x) t ()).dist_le_mul u v
  rw [Real.dist_eq] at he
  simp only [NNReal.coe_ofNat] at he
  linarith [(abs_le.mp he).2,h t]

theorem cap_eq (τ x : ℝ) : cap R τ x 1 =
    project R τ ⁻¹' reflectedEvent τ (box Unit) (fun _ => x) := by
  ext u
  constructor
  · intro h t
    exact ⟨fun _ => Coefficient.reflected_nonneg
      (prefix_bounded _ t ()) ⟨⟨t,Set.mem_Iic.mpr (le_refl t)⟩,rfl⟩ x,fun _ => h t⟩
  · exact fun h t => (h t).2 ()

theorem loose_sub (τ x b : ℝ) : loose R τ x b ⊆ cap R τ x b := by
  rintro u ⟨c,hc,h⟩ t
  exact (h t).trans hc.le

theorem cap_sub {c : ℝ} (h : c < b) : cap R τ x c ⊆ loose R τ x b :=
  fun _ hu => ⟨c,h,hu⟩

end RenewableSelfRevision.Heat
