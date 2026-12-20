import RenewableSelfRevision.HistoricalFieldPaths.Integer

/-! A right-continuous state observation from the sequence of recorded histories. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
open HistoricalFieldClosure.Stopping
namespace Sample
variable {E : Type*} [TopologicalSpace E]

def X (z : ℕ → Memory E) (t : ℝ) :=
  Tape.read (z (⌊t⌋₊+1)) (max t 0)

theorem right (z : ℕ → Memory E) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (X z) (Ici t) t := by
  refine (Tape.right (z (⌊t⌋₊+1)) t).congr_of_eventuallyEq ?_ (by simp [X,max_eq_left ht])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (Nat.lt_floor_add_one t))] with u hu hu'
  have hu0 : 0 ≤ u := ht.trans hu
  have he : ⌊u⌋₊ = ⌊t⌋₊ := (Nat.floor_eq_iff hu0).mpr ⟨(Nat.floor_le ht).trans hu,hu'⟩
  rw [X,max_eq_left hu0,he]

theorem truncate (z : ℕ → Memory E) (t : ℝ) : X z (max t 0) = X z t := by
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]
  simp [X,max_eq_right ht,Nat.floor_of_nonpos ht]

variable [MeasurableSpace E]

@[fun_prop] theorem at_time (t : ℝ) : Measurable (fun z : ℕ → Memory E => X z t) :=
  (Tape.read_meas _).comp (measurable_pi_apply _)

omit [TopologicalSpace E] in
theorem counted {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {f : Y → ℕ → E} (hf : ∀ i, Measurable (fun y => f y i))
    {g : Z → Y} {k : Z → ℕ} (hg : Measurable g) (hk : Measurable k) :
    Measurable (fun z => f (g z) (k z)) := by
  have he : Measurable (Function.uncurry f) := measurable_from_prod_countable_left hf
  exact he.comp (hg.prodMk hk)

theorem sample_meas [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] :
    Measurable (Function.uncurry (X (E:=E))) := by
  let F (n : ℕ) (p : (ℕ → Memory E) × ℝ) := X p.1 (upper n (max p.2 0))
  have hm (n) : Measurable (F n) := by
    have hu : Measurable (index n) :=
      (show Monotone (index n) from fun _ _ h =>
        Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))).measurable
    unfold F upper
    exact counted (f:=fun z i => X z (atGrid n i)) (fun k => at_time (atGrid n k))
      measurable_fst (show Measurable (fun p : (ℕ → Memory E) × ℝ => index n (max p.2 0))
        from hu.comp (measurable_snd.max measurable_const))
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun p => ?_)
  have hu : Tendsto (fun n => upper n (max p.2 0)) atTop (𝓝[≥] (max p.2 0)) := by
    simpa using upper_right (le_max_right p.2 0) 0
  have he := (right p.1 _ (le_max_right p.2 0)).tendsto.comp hu
  rw [truncate] at he
  exact he

end Sample

end RenewableSelfRevision.HistoricalFieldPaths
