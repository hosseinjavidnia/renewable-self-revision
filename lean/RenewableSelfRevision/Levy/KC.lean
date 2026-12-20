/-
Released under the Apache 2.0 license in LICENSE.
Uses the BrownianMotion continuity estimates by Rémy Degenne.
-/
import RenewableSelfRevision.Levy.Holder
import BrownianMotion.Continuity.KolmogorovChentsov
import Mathlib.MeasureTheory.Measure.Tight

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Levy
open ProbabilityTheory MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- The nonnegative interval has a finite one-dimensional covering bound.
Embed it isometrically in a bounded initial interval of the NNReal ray. -/
theorem interval_cover (T : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      HasBoundedInternalCoveringNumber (Set.univ : Set (Set.Icc (0:ℝ) T)) c 1 := by
  let f : Set.Icc (0:ℝ) T → ℝ≥0 := fun x => ⟨x.1, x.2.1⟩
  have hf : Isometry f := fun _ _ => rfl
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hsub : f '' Set.univ ⊆ Set.Ico (0:ℝ≥0) (n+1) := by
    rintro _ ⟨x, _, rfl⟩
    refine ⟨zero_le _, ?_⟩
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact lt_trans (x.2.2.trans_lt hn) (lt_add_one _)
  have he := isCoverWithBoundedCoveringNumber_Ico_nnreal
  have hb := (he.hasBoundedCoveringNumber n).subset hsub (by norm_num)
  refine ⟨2 ^ (1:ℝ) * (3 * ((n:ℝ≥0∞)+1)), by rw [ENNReal.rpow_one]; finiteness, ?_⟩
  intro ε hε
  rw [← hf.internalCoveringNumber_image]
  exact hb ε (by rwa [hf.ediam_image])

variable {T E : Type*} [MetricSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace C(T,E)] {S : Set (Measure C(T,E))}

/-- For all members of the family use one deterministic compact set. -/
theorem tight_of_kolmogorov {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0}
    (hT : HasBoundedInternalCoveringNumber (Set.univ : Set T) c d)
    (hc : c ≠ ∞) (hd : 0 < d) (hp : 0 < p) (hdq : d < q)
    (hb : 0 < β) (hb' : (β : ℝ) < (q-d)/p)
    (t₀ : T) (h0 : ∀ P ∈ S, ∀ᵐ x ∂P, x t₀ = 0)
    (hk : ∀ P ∈ S, IsKolmogorovProcess (fun t (x : C(T,E)) => x t) P p q M) :
    IsTightMeasureSet S := by
  borelize E
  let X : T → C(T,E) → E := fun t x => x t
  obtain ⟨D,hcnt,hD⟩ := TopologicalSpace.exists_countable_dense T
  haveI : Countable D := hcnt
  let V (x : C(T,E)) := ⨆ (s : D) (t : D), edist (x s) (x t) ^ p / edist s t ^ ((β:ℝ)*p)
  have hL : (M : ℝ≥0∞) * constL T c d p q (β:ℝ) < ∞ :=
    ENNReal.mul_lt_top (by simp) (constL_lt_top (hT.diam_lt_top hd) hc hd hp hdq hb')
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := ENNReal.exists_nat_pos_mul_gt hε.ne' hL.ne
  let A := ((n : ℝ≥0∞) ^ p⁻¹).toNNReal
  let K := closure (holderFamily t₀ E (A:ℝ) (β:ℝ))
  refine ⟨K, compact_holder _ _ (by exact_mod_cast hb), ?_⟩
  intro P hP
  have hX : IsKolmogorovProcess X P p q M := hk P hP
  have hv : Measurable V := by
    refine Measurable.iSup fun s => Measurable.iSup fun t => ?_
    exact Measurable.div (hX.measurable_edist.pow_const _) measurable_const
  have hint : ∫⁻ x, V x ∂P ≤ (M : ℝ≥0∞) * constL T c d p q (β:ℝ) :=
    countable_kolmogorov_chentsov hT hX.IsAEKolmogorovProcess hd hdq hb D
  have hbad : P {x | (n : ℝ≥0∞) ≤ V x} < ε :=
    (ENNReal.mul_lt_mul_left (by exact_mod_cast hn.ne') (by simp)).mp
      (((mul_meas_ge_le_lintegral hv n).trans hint).trans_lt hn')
  refine le_trans (measure_mono_ae ?_) hbad.le
  filter_upwards [h0 P hP] with x hx
  intro hout
  by_contra! hsmall
  have hvx : V x < (n : ℝ≥0∞) := lt_of_not_ge hsmall
  have hmem : x ∈ holderSet X D p (β:ℝ) := by
    refine ⟨hvx.trans (by simp), ?_⟩
    intro s t hst
    rw [edist_eq_zero.mp hst, edist_self]
  have hhold := holderWith_of_mem_holderSet hT hd hp hb hmem
  have hcoef : (V x ^ p⁻¹).toNNReal ≤ A :=
    ENNReal.toNNReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
      (ENNReal.rpow_le_rpow hvx.le (by positivity))
  exact hout (subset_closure (holder_from_dense hD x hx (hhold.mono hcoef)))

end RenewableSelfRevision.Levy
