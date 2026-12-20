import RenewableSelfRevision.JumpAudit.Trace
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {τ : Ω → ℝ} {F : ℕ → Set X} {R : Ω → Set X}

open Kinetic Predictor
open scoped Matrix Matrix.Norms.Operator

variable {S : Type*} [Fintype S] {Q : Mat S} {V : Matrix S Unit ℝ} {i : S}
theorem at_infinity (H : Restriction μ A τ Q V i) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (∫ s in (0:ℝ)..t, incoming Q V i s))
      atTop (𝓝 (μ A)) := by
  haveI : IsProbabilityMeasure μ := H.init ▸ H.data.prob (.inl i)
  have he : (⋃ t : ℝ, (A ∩ τ ⁻¹' Iic t)) = A := by
    ext w
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,
      fun h => mem_iUnion.mpr ⟨τ w,h,le_refl (τ w)⟩⟩
  have hm : Monotone (fun t : ℝ => A ∩ τ ⁻¹' Iic t) :=
    fun _ _ h _ hw => ⟨hw.1,le_trans hw.2 h⟩
  have hh := tendsto_measure_iUnion_atTop (μ:=μ) hm
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,←H.formula ht,measureReal_def,ENNReal.ofReal_toReal
    (measure_ne_top μ _)]

structure FiniteChain (μ : Measure Ω) (A : Set Ω) (R : Ω → Set X) (F : ℕ → Set X)
    (τ : Ω → ℝ) (S : ℕ → Type*) [∀ m, Fintype (S m)] where
  trace : Trace μ A R F τ
  live : ∀ m, Mat (S m)
  target : ∀ m, Matrix (S m) Unit ℝ
  start : ∀ m, S m
  flux : ∀ m, Restriction μ (inside A R F m) τ (live m) (target m) (start m)

namespace FiniteChain
variable {J : ℕ → Type*} [∀ m, Fintype (J m)] (H : FiniteChain μ A R F τ J)

def density (m : ℕ) := incoming (H.live m) (H.target m) (H.start m)
def calculate (m : ℕ) (t : ℝ) :=
  ENNReal.ofReal (∫ s in (0:ℝ)..t, H.density m s)
def cost (m : ℕ) := ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s * H.density m s)

theorem identity {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    H.calculate m t = μ (inside A R F m ∩ τ ⁻¹' Iic t) := by
  haveI : IsProbabilityMeasure μ := (H.flux m).init ▸ (H.flux m).data.prob (.inl (H.start m))
  rw [calculate,density,← (H.flux m).formula ht,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem distribution {t : ℝ} (ht : 0 ≤ t) : Monotone (fun m => H.calculate m t) ∧
    Tendsto (fun m => H.calculate m t) atTop (𝓝 (μ (A ∩ τ ⁻¹' Iic t))) := by
  simp_rw [H.identity ht]
  exact ⟨fun _ _ h => measure_mono (inter_subset_inter_left _ (H.trace.mono h)),H.trace.cutoff t⟩

theorem eventual :
    (∀ m, Tendsto (H.calculate m) atTop (𝓝 (μ (inside A R F m)))) ∧
    Monotone (fun m => μ (inside A R F m)) ∧
    Tendsto (fun m => μ (inside A R F m)) atTop (𝓝 (μ A)) :=
  ⟨fun m => at_infinity (H.flux m),fun _ _ h => measure_mono (H.trace.mono h),H.trace.all⟩

theorem expected (m : ℕ) :
    H.cost m = ∫⁻ w in inside A R F m, ENNReal.ofReal (τ w) ∂μ :=
  ((H.flux m).weighted H.trace.clock (fun w h => H.trace.positive w h.1)).symm

theorem formation_time (h : 0 < μ A) :
    Monotone H.cost ∧ Tendsto H.cost atTop (𝓝 (∫⁻ w in A, ENNReal.ofReal (τ w) ∂μ)) ∧
    Tendsto (fun m => H.cost m / μ A)
      atTop (𝓝 ((∫⁻ w in A, ENNReal.ofReal (τ w) ∂μ) / μ A)) := by
  have he : H.cost = fun m => ∫⁻ w in inside A R F m, ENNReal.ofReal (τ w) ∂μ :=
    funext H.expected
  rw [he]
  exact ⟨fun _ _ h => lintegral_mono_set (H.trace.mono h),H.trace.age,
    ENNReal.Tendsto.div_const H.trace.age (Or.inr h.ne')⟩

end FiniteChain
end RenewableSelfRevision.JumpAudit
