/-
Released under the Apache 2.0 license in LICENSE.
-/
import RenewableSelfRevision.Levy.Convergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Characteristic convergence of finite-dimensional marginals on path space. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open BoundedContinuousFunction MeasureTheory Filter Real NormedSpace
open scoped Topology
variable {T D E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def onPoint (x : C(T,E)) (t : T) : StrongDual ℝ E →ₗ[ℝ] ℝ where
  toFun := fun a => a (x t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cylinder (τ : D → T) : C(T,E) →ₗ[ℝ] (D →₀ StrongDual ℝ E) →ₗ[ℝ] ℝ where
  toFun := fun x => Finsupp.lsum ℝ (fun d => onPoint x (τ d))
  map_add' := by
    intro x y
    ext a
    simp [onPoint]
  map_smul' := by
    intro c x
    ext a
    simp [onPoint]

theorem cylinder_eval (τ : D → T) (x : C(T,E)) (a : D →₀ StrongDual ℝ E) :
    cylinder τ x a = ∑ d ∈ a.support, a d (x (τ d)) := rfl

theorem cylinder_separates {τ : D → T} (hτ : DenseRange τ)
    (x : C(T,E)) (hx : x ≠ 0) : cylinder τ x ≠ 0 := by
  intro h
  apply hx
  ext t
  apply congrFun (hτ.equalizer x.continuous continuous_const ?_) t
  funext d
  apply eq_zero_of_forall_dual_eq_zero ℝ
  intro a
  simpa [cylinder, onPoint] using DFunLike.congr_fun h (Finsupp.single d a)

/-- A joint Fourier test of a finite tuple of observations. -/
def pathPhase {m : ℕ} (t : Fin m → T) (a : Fin m → StrongDual ℝ E)
    (x : C(T,E)) : ℂ :=
  Complex.exp ((↑(∑ k, a k (x (t k))) : ℂ) * Complex.I)

variable [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace C(T,E)] [BorelSpace C(T,E)]
  {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure C(T,E)}
  {ν : ProbabilityMeasure C(T,E)}

/-- Tightness and convergence of the joint characteristic functions at
finite lists of times drawn from any fixed dense family are sufficient. -/
theorem weak_paths_of_dense_char {τ : D → T} (hτ : DenseRange τ)
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure C(T,E)))))
    (hc : ∀ (m : ℕ) (d : Fin m → D) (a : Fin m → StrongDual ℝ E),
      Tendsto (fun n => ∫ x, pathPhase (τ ∘ d) a x ∂(μ n)) l
        (𝓝 (∫ x, pathPhase (τ ∘ d) a x ∂ν))) : Tendsto μ l (𝓝 ν) := by
  letI : TopologicalSpace (D →₀ StrongDual ℝ E) := ⊥
  letI : DiscreteTopology (D →₀ StrongDual ℝ E) := ⟨rfl⟩
  have hL : Continuous fun p : C(T,E) × (D →₀ StrongDual ℝ E) => cylinder τ p.1 p.2 := by
    refine continuous_prod_of_discrete_right.mpr fun w => ?_
    simp only [cylinder_eval]
    exact continuous_finset_sum _ fun d _ => (w d).continuous.comp
      (continuous_eval_const (τ d))
  refine weak_of_pairing (μ := μ) (ν := ν) (W := D →₀ StrongDual ℝ E) (L := cylinder (E := E) τ) ht hL (cylinder_separates (E := E) hτ) ?_
  intro w
  let m := Fintype.card w.support
  let e : Fin m ≃ w.support := (Fintype.equivFin w.support).symm
  let d : Fin m → D := fun j => e j
  let a : Fin m → StrongDual ℝ E := fun j => w (d j)
  have heq (x : C(T,E)) : char (L := cylinder (E := E) τ) continuous_probChar hL w x = pathPhase (τ ∘ d) a x := by
    rw [char_apply, probChar_apply, cylinder_eval, pathPhase]
    have heqn : (∑ j, a j (x ((τ ∘ d) j))) = ∑ t ∈ w.support, w t (x (τ t)) := by
      exact (Fintype.sum_equiv e _ (fun t => w t (x (τ t))) (fun j => rfl)).trans
        (w.support.sum_attach (fun t => w t (x (τ t))))
    rw [heqn]
  simp_rw [heq]
  exact hc m d a

theorem weak_paths_of_char
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure C(T,E)))))
    (hc : ∀ (m : ℕ) (t : Fin m → T) (a : Fin m → StrongDual ℝ E),
      Tendsto (fun n => ∫ x, pathPhase t a x ∂(μ n)) l
        (𝓝 (∫ x, pathPhase t a x ∂ν))) : Tendsto μ l (𝓝 ν) :=
  weak_paths_of_dense_char (τ := id) denseRange_id ht hc

variable [MeasurableSpace E] [BorelSpace E]

def samples {m : ℕ} (t : Fin m → T) (P : ProbabilityMeasure C(T,E)) :
    ProbabilityMeasure (Fin m → E) :=
  P.map (f := fun x j => x (t j))
    (continuous_pi (fun j => continuous_eval_const (t j))).measurable.aemeasurable

omit [CompactSpace T] [T2Space T] [SecondCountableTopology T] [CompleteSpace E] in
theorem samples_integral {m : ℕ} (t : Fin m → T) (P : ProbabilityMeasure C(T,E))
    (a : Fin m → StrongDual ℝ E) :
    let b : StrongDual ℝ (Fin m → E) := ∑ k, (a k).comp (ContinuousLinearMap.proj k)
    (∫ x, probCharDual b x ∂samples t P) = ∫ x, pathPhase t a x ∂P := by
  intro b
  rw [samples, ProbabilityMeasure.toMeasure_map, integral_map _ (probCharDual b).continuous.aestronglyMeasurable]
  congr 1
  funext x
  simp [probCharDual_apply, pathPhase, b, ContinuousLinearMap.sum_apply]
  exact (continuous_pi (fun j => continuous_eval_const (t j))).measurable.aemeasurable

theorem weak_paths_iff_dense_samples {τ : D → T} (hτ : DenseRange τ)
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure C(T,E))))) :
    Tendsto μ l (𝓝 ν) ↔ ∀ (m : ℕ) (d : Fin m → D),
      Tendsto (fun n => samples (τ ∘ d) (μ n)) l (𝓝 (samples (τ ∘ d) ν)) := by
  constructor
  · intro h m d
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h
      (f := fun x j => x ((τ ∘ d) j)) (continuous_pi (fun j => continuous_eval_const _))
  · intro h
    apply weak_paths_of_dense_char hτ ht
    intro m d a
    simp_rw [← samples_integral]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (h m d) _

theorem weak_paths_iff_samples
    (ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure C(T,E))))) :
    Tendsto μ l (𝓝 ν) ↔ ∀ (m : ℕ) (t : Fin m → T),
      Tendsto (fun n => samples t (μ n)) l (𝓝 (samples t ν)) :=
  weak_paths_iff_dense_samples (τ := id) denseRange_id ht

end RenewableSelfRevision.Levy
