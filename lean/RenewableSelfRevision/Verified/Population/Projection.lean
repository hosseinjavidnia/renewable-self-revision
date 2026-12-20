import RenewableSelfRevision.Verified.Population.ProjectFinite

noncomputable section
namespace Population.Projection
open ProbabilityTheory MeasureTheory Filter Set Topology
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal NNReal Classical

theorem mono (a : Rates) (s : State) (w : Tree) :
    Monotone (fun n => scan a n s w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s w with
  | zero => exact bot_le
  | succ n ih =>
    simp only [scan]
    cases pick a s (root w).2 with
    | none => exact le_rfl
    | some i =>
      dsimp only [extend]
      cases destination s i with
      | none => exact le_rfl
      | some z => exact ⟨add_le_add le_rfl (ih z (sub false w)).1,
          add_le_add le_rfl (ih z (sub false w)).2⟩

def result (a : Rates) (s : State) (w : Tree) : Pair :=
  (⨆ n, (scan a n s w).1, ⨆ n, (scan a n s w).2)

def original (s : State) (w : History) : Pair := (offspring (stream s w), lifetime s w)

theorem result_meas (a : Rates) (s : State) : Measurable (result a s) :=
  (Measurable.iSup fun n => (scan_meas a n s).fst).prodMk
    (Measurable.iSup fun n => (scan_meas a n s).snd)

theorem original_meas (s : State) : Measurable (original s) :=
  (Measurable.iSup fun n => (old_meas n s).fst).prodMk
    (Measurable.iSup fun n => (old_meas n s).snd)

theorem convergence {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v : ℕ → X → Pair) (r : X → Pair) (hv : ∀ n, Measurable (v n))
    (ht : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (r x))) (f : BoundedContinuousFunction Pair ℝ≥0) :
    Tendsto (fun n => ∫⁻ x, (f (v n x) : ℝ≥0∞) ∂μ) atTop (𝓝 (∫⁻ x, (f (r x) : ℝ≥0∞) ∂μ)) := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image f.continuous).bddAbove
  have hc : Continuous (fun p => (f p : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞))
    (fun n => hc.measurable.comp (hv n)) (fun n => Eventually.of_forall fun x => ?_)
    (by simp) (Eventually.of_forall fun x => (hc.tendsto _).comp (ht x))
  exact ENNReal.coe_le_coe.mpr (hC ⟨_,mem_univ _,rfl⟩)

/-- Equality of the entire joint law, including the dependence between
the number of faithful births and time until the individual's loss. -/
theorem joint_law (a : Rates) (s : State) :
    law.map (result a s) = (draws a.rates).map (original s) := by
  haveI := Measure.isProbabilityMeasure_map (μ:=law) (result_meas a s).aemeasurable
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hf : Measurable (fun z => (f z : ℝ≥0∞)) := (ENNReal.continuous_coe.comp f.continuous).measurable
  rw [lintegral_map hf (result_meas a s),lintegral_map hf (original_meas s)]
  have h₁ := convergence law (fun n => scan a n s) (result a s) (fun n => scan_meas a n s)
    (fun w => (tendsto_atTop_iSup (f:=fun n => (scan a n s w).1)
        (fun _ _ h => (mono a s w h).1)).prodMk_nhds
      (tendsto_atTop_iSup (f:=fun n => (scan a n s w).2)
        (fun _ _ h => (mono a s w h).2))) f
  have h₂ := convergence (draws a.rates) (fun n => old n s) (original s) (fun n => old_meas n s)
    (fun w => (tendsto_atTop_iSup (f:=fun n => count n (stream s w))
        (fun _ _ h => count_mono h (stream s w))).prodMk_nhds
      (tendsto_atTop_iSup (f:=fun n => RenewableSelfRevision.Parent.elapsed 0 n s w)
        (fun _ _ h => RenewableSelfRevision.Parent.monotone h s w))) f
  exact tendsto_nhds_unique (h₁.congr (fun n => pair_int a n s _ hf)) h₂

theorem projected_parent (a : Rates) :
    (∫⁻ w, (result a intact w).1 ∂law) =
      ENNReal.ofReal (value a.q a.u a.r a.d (a.δ+a.ρ) a.b) ∧
    (∫⁻ w, (result a intact w).2 ∂law) = ENNReal.ofReal (1/(a.δ+a.ρ)) ∧
    (∫⁻ w, (result a intact w).2 ∂law) ≠ ⊤ := by
  have hh (f : Pair → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ w, f (result a intact w) ∂law) =
        ∫⁻ w, f (original intact w) ∂draws a.rates := by
    rw [←lintegral_map hf (result_meas a intact),joint_law,lintegral_map hf (original_meas intact)]
  rw [hh Prod.fst measurable_fst,hh Prod.snd measurable_snd]
  exact one_parent a

/-- One observed vertex including the terminal holding time. A vacant
vertex has both contributions zero. The dummy off-support mark has both
contributions zero and is excluded almost surely by Population.regular. -/
def entry (f : Bool → Rates) (s : Option Person) (w : Tree) : Pair :=
  match s with
  | none => 0
  | some (g,t) =>
    match pick (f g) t (root w).2 with
    | none => 0
    | some i => (if i = faithful then 1 else 0,
        ENNReal.ofReal ((forest f).wait (some (g,t)) w))

def read (f : Bool → Rates) (s : Option Person) (w : Tree) (i : Node) :=
  entry f ((forest f).state s w i) (Model.below w i)

def subtotal (f : Bool → Rates) (s : Option Person) (n : ℕ) (w : Tree) :=
  ∑ j ∈ Finset.range n, read f s w (List.replicate j false)

theorem subtotal_next (f : Bool → Rates) (s : Option Person) (n : ℕ) (w : Tree) :
    subtotal f s (n+1) w =
      entry f s w + subtotal f ((forest f).update s w false) n (sub false w) := by
  rw [subtotal,Finset.sum_range_succ',add_comm,subtotal]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  rw [List.replicate_succ]
  rfl

theorem subtotal_dead (f : Bool → Rates) (n : ℕ) (w : Tree) :
    subtotal f none n w = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [read,Model.dead]
  rfl

theorem all_false (f : Bool → Rates) (g : Bool) (n : ℕ) (s : State) (w : Tree) :
    subtotal f (some (g,s)) n w = scan (f g) n s w := by
  induction n generalizing w s with
  | zero => simp [subtotal,scan];rfl
  | succ n ih =>
    rw [subtotal_next,entry,scan,Model.update]
    change _ + subtotal f ((pick (f g) s (root w).2).bind (fun i => next g s i false))
      n (sub false w) = _
    cases h : pick (f g) s (root w).2 with
    | none =>
      change (0:Pair) + subtotal f none n (sub false w) = 0
      rw [subtotal_dead,zero_add]
    | some i =>
      have hi := (selected _ _ h).1
      simp only [Option.bind_some,next,extend]
      cases he : destination s i with
      | none =>
        have hn : i ≠ faithful := by
          rintro rfl
          cases s <;> simp [active,destination] at hi he
        rw [Option.map_none,subtotal_dead,add_zero,if_neg hn]
        rfl
      | some z =>
        rw [Option.map_some,ih]
        rfl

def observed (f : Bool → Rates) (g : Bool) (s : State) (w : Tree) : Pair :=
  (⨆ n, (subtotal f (some (g,s)) n w).1, ⨆ n, (subtotal f (some (g,s)) n w).2)

theorem observed_eq (f : Bool → Rates) (g : Bool) (s : State) :
    observed f g s = result (f g) s := by
  funext w
  simp only [observed,all_false,result]

theorem projection (f : Bool → Rates) (g : Bool) :
    let a := f g
    law.map (observed f g intact) = (draws a.rates).map (original intact) ∧
    (∫⁻ w, (observed f g intact w).1 ∂law) =
      ENNReal.ofReal (value a.q a.u a.r a.d (a.δ+a.ρ) a.b) ∧
    (∫⁻ w, (observed f g intact w).2 ∂law) = ENNReal.ofReal (1/(a.δ+a.ρ)) ∧
    (∫⁻ w, (observed f g intact w).2 ∂law) ≠ ⊤ := by
  intro a
  rw [observed_eq]
  exact ⟨joint_law a intact,projected_parent a⟩

end Population.Projection
