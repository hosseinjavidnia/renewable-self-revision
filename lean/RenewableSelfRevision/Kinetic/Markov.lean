import RenewableSelfRevision.Predictor.Distance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Markov matrices with the induced sup operator norm. A time path of
generators is extended outside its observation window by any bounded
measurable extension satisfying the same conditions, for example zero. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

abbrev Mat (S : Type*) := Matrix S S ℝ

variable {S : Type*} [Fintype S] {P R : Mat S} {c : ℝ} {Q : ℝ → Mat S}

structure Stochastic (P : Mat S) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1

theorem Stochastic.subkernel (h : Stochastic P) : Subkernel P :=
  ⟨h.nn,fun i => (h.rows i).le⟩

theorem Stochastic.id : Stochastic (1 : Mat S) :=
  ⟨Subkernel.id.nn,by intro i; simp [Matrix.one_apply]⟩

theorem Stochastic.mul (h : Stochastic P) (k : Stochastic R) : Stochastic (P*R) := by
  refine ⟨(h.subkernel.mul k.subkernel).nn,fun i => ?_⟩
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum,k.rows,mul_one,h.rows]

theorem Stochastic.closed {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Mat S}
    (h : Tendsto f l (𝓝 P)) (hf : ∀ i, Stochastic (f i)) : Stochastic P := by
  have he (i j : S) : Tendsto (fun n => f n i j) l (𝓝 (P i j)) :=
    (continuous_apply_apply i j).continuousAt.tendsto.comp h
  refine ⟨fun i j => ge_of_tendsto' (he i j) fun n => (hf n).nn i j,fun i => ?_⟩
  exact tendsto_nhds_unique (tendsto_finset_sum _ (fun j _ => he i j))
    (tendsto_const_nhds.congr (fun n => ((hf n).rows i).symm))

structure Generator (P : Mat S) : Prop where
  off : ∀ i j, i ≠ j → 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 0

theorem Generator.killed (h : Generator P) : Killed P :=
  ⟨h.off,fun i => (h.rows i).le⟩

theorem Generator.uniform (h : Generator P) (hc : 0 < c) (hb : ‖P‖ ≤ c) :
    Stochastic (Step P c) := by
  refine ⟨(h.killed.uniform hc (fun i => (diagonal_le _ _).trans hb)).nn,fun i => ?_⟩
  simp only [Step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,
    Stochastic.id.rows,h.rows,mul_zero,add_zero]

structure Bounded (Q : ℝ → Mat S) (c : ℝ) : Prop where
  pos : 0 < c
  measurable : StronglyMeasurable Q
  gen : ∀ t, Generator (Q t)
  bound : ∀ t, ‖Q t‖ ≤ c

namespace Bounded
theorem enlarge {d : ℝ} (h : Bounded Q c) (hc : c ≤ d) : Bounded Q d :=
  ⟨h.pos.trans_le hc,h.measurable,h.gen,fun t => (h.bound t).trans hc⟩

theorem uniform (h : Bounded Q c) (t : ℝ) : Stochastic (Step (Q t) c) :=
  (h.gen t).uniform h.pos (h.bound t)

theorem measurable_step (h : Bounded Q c) :
    StronglyMeasurable (fun t => Step (Q t) c) := by
  unfold Step
  exact stronglyMeasurable_const.add (stronglyMeasurable_const.smul h.measurable)

theorem integrable (h : Bounded Q c) (a b : ℝ) : IntervalIntegrable Q volume a b := by
  refine (intervalIntegrable_const (c:=c)).mono_fun
    h.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (h.bound x).trans (Real.le_norm_self _)

theorem integrable_step (h : Bounded Q c) (a b : ℝ) :
    IntervalIntegrable (fun t => Step (Q t) c) volume a b := by
  refine (intervalIntegrable_const (c:=(1:ℝ))).mono_fun
    h.measurable_step.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (h.uniform x).subkernel.norm.trans (Real.le_norm_self _)

end Bounded
end RenewableSelfRevision.Kinetic
