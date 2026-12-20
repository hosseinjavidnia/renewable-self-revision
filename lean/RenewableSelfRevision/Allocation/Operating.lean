import RenewableSelfRevision.Allocation.Physical

/-! Plug the computed allocation region directly into the weighted
history model, with the physical guard at each scheduled observation. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)
open Joint Service Probe Upper
variable (d : J → ℝ) (U : Finset J) (y : I → ℝ) {B : ℝ}
variable (D : ℝ → J → ℝ)

omit [Fintype I] [Fintype J] in
theorem finite_size (j : J) {C : ℝ}
    (h : ∀ᶠ B : ℝ in atTop, |D B j - B*d j| ≤ C) :
    Tendsto (fun b => D b j/b) atTop (𝓝 (d j)) := by
  have ht := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_div_atTop C
  have hl := ht.const_sub (d j)
  have hu := ht.const_add (d j)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [h,eventually_gt_atTop 0] with b hb hb' <;>
    simp only [id] <;> field_simp <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

variable {S A Z E V κ : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype Z] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Markov.Law Z A) (o : Z) (Y : Z → A → E) (P : E →L[ℝ] V)
  (M : Perron.Block S A) (f : Z → S) (J₀ : S → A → V) (t : V →L[ℝ] ℝ) (r : V)
  (size : V → ℝ) (L : κ → Z → A → List ℝ) (R : I → Z → A → List ℝ)
  (ℓ : I → E →L[ℝ] ℝ) (schedule : Schedule I Z A Unit)
open Markov.Law

theorem operating {k : ℝ}
    (hc : clear N d)
    (ht : ∀ j, Tendsto (fun b => D b j/b) atTop (𝓝 (d j)))
    (hn : ∀ᶠ B in atTop, ∀ j, 0 ≤ D B j)
    (hl : lift Q Y P M f J₀ t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hg : Gauge size k) :
    Bounds (physical M f) (counted Q Y P (funded_checks Q L R (assay N D) schedule) size)
      (basePrice M J₀ t r) (threshold Q o Y ℓ P (domain N d)) := by
  obtain ⟨_,hd⟩ := geometry N d hc
  obtain ⟨_,hr⟩ := readiness Q L R (assay N D) schedule hd (operating_test N d D hc ht hn)
  exact Joint.bounds Q o Y P M f J₀ t r _ size L R ℓ _ hl hy hL he hd hg hr

end RenewableSelfRevision.Allocation
