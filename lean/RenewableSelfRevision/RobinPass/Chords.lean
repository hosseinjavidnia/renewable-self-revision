import RenewableSelfRevision.RobinPass.Episode

/-! A scalar chord in either direction has positive weighted probability
in every tube, uniformly in the initial deficit whenever the same tube
works. The ambient covariance may be singular. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient LogConcave Service Upper MeasureTheory Filter Topology Set
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  {δ p x t : ℝ} {u : C(ℝ≥0,E)}

def follows (p δ : ℝ) (u : C(ℝ≥0,E)) :=
  ∀ t ∈ Icc (0:ℝ) 1, |uses (resources R) u t (.inr ()) - t*p| ≤ δ/4

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem realize_scalar (hv : 0 < variance R D) (p : ℝ) :
    ∃ a : ι → ℝ, R (D a) () = p := by
  let f := coordinate.comp R
  have he : f (drift D f) = variance R D := by
    rw [drift_eval,variance,energy_real]
    simp only [f,sq]
  refine ⟨(p/variance R D) • fun i => f (D (Pi.single i (1:ℝ))),?_⟩
  change f (D _) = p
  rw [map_smul,map_smul,smul_eq_mul,← drift,he,div_mul_cancel₀ _ hv.ne']

theorem tube_lower (hv : 0 < variance R D) (p : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x w : ℝ, ∀ H : Set ℝ, MeasurableSet H →
      (∀ u, follows R p δ u → u ∈ admissible R 1 w x H) → c ≤ episode R D g 1 w x H := by
  obtain ⟨a,ha⟩ := realize_scalar R D hv p
  obtain ⟨r,hr,h⟩ := Join.radius (resources R) g hd
  obtain ⟨c,hc,he⟩ := Join.uniform_tubes D ‖a‖ hr
  let d := Real.exp (g (D a)-1/2)
  have hd' : 0 < d := Real.exp_pos _
  let A := Join.centered 1 ⁻¹' Metric.ball (segment (D a)) r
  have hm : MeasurableSet A := (Join.centered_measurable 1) Metric.isOpen_ball.measurableSet
  refine ⟨c*d,mul_pos hc hd',?_⟩
  intro x w H hH hA
  have hx : c ≤ (law D).real A := he a le_rfl
  refine (mul_le_mul_of_nonneg_right hx hd'.le).trans ?_
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    indicator_nonneg (fun _ _ => hd'.le) _) (reward_integrable R D g x w zero_le_one hH)
  apply Eventually.of_forall
  intro u
  dsimp only
  by_cases hu : u ∈ A
  · obtain ⟨ht,hg⟩ := h (D a) u hu
    have hu' := hA u (by
      intro t ht'
      rw [← ha]
      exact ht t ht' (.inr ()))
    rw [indicator_of_mem hu,reward,indicator_of_mem hu',mark,Real.toNNReal_one]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hg).1])
  · rw [indicator_of_notMem hu]
    exact reward_nn ..

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem follows_bounds (hu : follows R p δ u) (ht : t ∈ Icc 0 1) :
    x + t*p - δ/4 ≤ position R x u t ∧
      position R x u t ≤ max (x+t*p) (max 0 (t*p)) + δ/2 := by
  have ht' := abs_le.mp (hu t ht)
  let a := uses (resources R) u t (.inr ())
  let m := max (x+t*p) (max 0 (t*p))
  have hd : 0 ≤ δ := by linarith
  constructor
  · apply le_trans _ (reflected_bounds (useHistory_bdd (resources R) u t _) x a).1
    unfold a
    linarith
  · apply (reflected_le_iff (useHistory_bdd (resources R) u t _)).mpr
    constructor
    · linarith [le_max_left (x+t*p) (max 0 (t*p))]
    · rintro _ ⟨s,hs,rfl⟩
      have hh := (abs_le.mp (hu s ⟨hs.1,hs.2.trans ht.2⟩)).1
      rcases le_total 0 p with hp | hp
      · have hb : t*p ≤ m := (le_max_right ..).trans (le_max_right ..)
        linarith [mul_nonneg hs.1 hp]
      · have hb : 0 ≤ m := (le_max_left ..).trans (le_max_right ..)
        linarith [mul_le_mul_of_nonpos_right hs.2 hp]

end RenewableSelfRevision.RobinPass
