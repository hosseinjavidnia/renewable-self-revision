import RenewableSelfRevision.HistoricalFieldAudit.Cosh

/-! Maximal inequality on arbitrary time intervals by finite first crossings. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Mode
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable (m : Mode)

def cross (b : ℝ) (s : ℝ≥0) : Set Path := {w | b < |m.c s * w (m.U s)|}
def grid (b : ℝ) (S : Finset ℝ≥0) : Set Ω := raw ⁻¹' (⋃ s ∈ S, m.cross b s)

theorem open_cross (b : ℝ) (s : ℝ≥0) : IsOpen (m.cross b s) := by
  apply isOpen_lt continuous_const
  fun_prop

theorem grid_meas (b : ℝ) (S : Finset ℝ≥0) : MeasurableSet (m.grid b S) :=
  raw_measurable (isOpen_iUnion fun s => isOpen_iUnion fun _ => m.open_cross b s).measurableSet

theorem grid_compl (b : ℝ) {S : Finset ℝ≥0} {s : ℝ≥0} (hs : ∀ t ∈ S, t ≤ s) :
    (m.grid b S)ᶜ = m.evt s (⋃ t ∈ S, m.cross b t)ᶜ := by
  have he (ω : Ω) (t : ℝ≥0) (ht : t ∈ S) :
      raw ω ∈ m.cross b t ↔ m.past s ω ∈ m.cross b t := by
    simp [cross,past,Wiener.stopped,min_eq_left (m.Umono (hs t ht))]
  ext ω
  simp only [grid,evt,Set.mem_compl_iff,Set.mem_preimage,Set.mem_iUnion]
  exact not_congr (exists_congr fun t => exists_congr fun ht => he ω t ht)

theorem grid_step {s t : ℝ≥0} (hst : s ≤ t) (u b : ℝ)
    {S : Finset ℝ≥0} (hs : ∀ r ∈ S, r ≤ s) :
    (∫ ω in (m.grid b S)ᶜ, m.test u t ω ∂gaussianLimit) ≤
      ∫ ω in (m.grid b S)ᶜ, m.test u s ω ∂gaussianLimit := by
  rw [m.grid_compl b hs]
  simpa only [add_tsub_cancel_of_le hst] using
    m.test_step s (t-s) _ (isOpen_iUnion fun r => isOpen_iUnion fun _ : r ∈ S =>
      m.open_cross b r).measurableSet.compl u

theorem grid_optional {T : ℝ≥0} {u b H : ℝ}
    (hH : ∀ s ≤ T, ∀ ω : Ω, b < |m.Z s ω| → H ≤ m.test u s ω)
    (S : Finset ℝ≥0) (t : ℝ≥0) (hs : ∀ s ∈ S, s ≤ t) (ht : t ≤ T) :
    gaussianLimit.real (m.grid b S) * H +
      (∫ ω in (m.grid b S)ᶜ, m.test u t ω ∂gaussianLimit) ≤ 1 := by
  induction S using Finset.induction_on_max generalizing t with
  | h0 =>
    have he := m.grid_step (show 0 ≤ t from zero_le _) u b (S:=∅) (by simp)
    simpa [grid,m.test_initial] using he
  | step s S hS ih =>
    have hst := hs s (by simp)
    have hT := hst.trans ht
    have hu : ∀ r ∈ insert s S, r ≤ s := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      exact (hS r hr).le
    have hstep := m.grid_step hst u b hu
    have hprev := ih s (fun r hr => (hS r hr).le) hT
    let A := m.grid b S
    let B := m.grid b (insert s S)
    let C := B \ A
    have hA := m.grid_meas b S
    have hB := m.grid_meas b (insert s S)
    have hC : MeasurableSet C := hB.diff hA
    have hAB : A ⊆ B := by
      unfold A B grid
      rw [Finset.set_biUnion_insert]
      exact Set.preimage_mono Set.subset_union_right
    have eB : B = A ∪ C := by unfold C; grind
    have eA : Aᶜ = C ∪ Bᶜ := by unfold C; grind
    have h₁ : Disjoint A C := Set.disjoint_sdiff_right
    have h₂ : Disjoint C Bᶜ := Set.disjoint_left.mpr fun _ h h' => h' h.1
    have e₁ : gaussianLimit.real B = gaussianLimit.real A + gaussianLimit.real C :=
      (congrArg gaussianLimit.real eB).trans (measureReal_union h₁ hC)
    have e₂ : (∫ ω in Aᶜ, m.test u s ω ∂gaussianLimit) =
        (∫ ω in C, m.test u s ω ∂gaussianLimit) +
        ∫ ω in Bᶜ, m.test u s ω ∂gaussianLimit := by
      rw [eA,setIntegral_union h₂ hB.compl (m.test_int u s).integrableOn
        (m.test_int u s).integrableOn]
    have hc : gaussianLimit.real C * H ≤ ∫ ω in C, m.test u s ω ∂gaussianLimit := by
      rw [← smul_eq_mul,← setIntegral_const]
      refine setIntegral_mono_on (integrable_const H).integrableOn
        (m.test_int u s).integrableOn hC fun ω hw => hH s hT ω ?_
      have hx := hw.1
      unfold B grid at hx
      rw [Finset.set_biUnion_insert] at hx
      exact Or.resolve_right hx hw.2
    change gaussianLimit.real B * H + _ ≤ 1
    rw [e₁,add_mul]
    change gaussianLimit.real A * H + (∫ ω in Aᶜ, _ ∂gaussianLimit) ≤ 1 at hprev
    rw [e₂] at hprev
    linarith only [hstep,hprev,hc]

end RenewableSelfRevision.HistoricalFieldAudit.Mode
