import RenewableSelfRevision.Verified.Population.ProjectCell

noncomputable section
namespace Population.Projection
open ProbabilityTheory MeasureTheory Filter Set Topology
open RenewableSelfRevision.Parent RenewableSelfRevision.Parent.Channel
open RenewableSelfRevision.HistoricalBasal.Repaired RenewableSelfRevision.HistoricalBasal.Repaired.State
open scoped ENNReal Classical
abbrev Pair := ℝ≥0∞ × ℝ≥0∞

def extend (s : State) (i : Channel) (t : ℝ) (v : State → Pair) : Pair :=
  match destination s i with
  | none => (0, ENNReal.ofReal t)
  | some z => ((if i = faithful then 1 else 0)+(v z).1,ENNReal.ofReal t + (v z).2)

def scan (a : Rates) : ℕ → State → Tree → Pair
  | 0, _, _ => (0,0)
  | n+1, s, w =>
    match pick a s (root w).2 with
    | none => (0,0)
    | some i => extend s i (clock (root w) / rate a s) (fun z => scan a n z (sub false w))

def old (n : ℕ) (s : State) (w : History) : Pair :=
  (count n (stream s w), RenewableSelfRevision.Parent.elapsed 0 n s w)

theorem old_meas (n : ℕ) (s : State) : Measurable (old n s) :=
  ((count_meas n).comp (stream_meas s)).prodMk (elapsed_meas 0 n s)

theorem old_step (n : ℕ) (s : State) {i : Channel} (hi : i ∈ active s) {w : History}
    (hw : w 0 ∈ win (active s) i) :
    old (n+1) s w = extend s i (w 0 i) (fun z => old n z (rest w)) := by
  have he : RenewableSelfRevision.Parent.holding s (w 0) = w 0 i := by
    refine le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ fun j hj => ?_)
    by_cases h : j=i
    · exact h ▸ le_rfl
    · exact (hw j hj h).le
  rw [old,stream_eq s i hi w hw,RenewableSelfRevision.Parent.elapsed,he,suffix_win _ hi hw]
  unfold branch extend later
  cases h : destination s i with
  | none => simp
  | some z =>
    rw [count]
    simp [old,prependMark]

theorem scan_meas (a : Rates) (n : ℕ) (s : State) : Measurable (scan a n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    intro B hB
    let f : Option Channel → Tree → Pair := fun k w => match k with
      | none => (0,0)
      | some i => extend s i (clock (root w)/rate a s) (fun z => scan a n z (sub false w))
    apply patch a s f B
    intro k
    suffices Measurable (f k) from this hB
    cases k with
    | none => exact measurable_const
    | some i =>
      dsimp only [f,extend]
      cases destination s i with
      | none => dsimp only; fun_prop
      | some z =>
        exact (measurable_const.add ((ih z).comp (sub_meas false)).fst).prodMk
          ((show Measurable (fun w => ENNReal.ofReal (clock (root w)/rate a s)) from by fun_prop).add
            ((ih z).comp (sub_meas false)).snd)

theorem aux_meas {X : Type} [MeasurableSpace X] {v : State → X → Pair}
    (h : ∀ s, Measurable (v s)) (s : State) (i : Channel)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    Measurable (Function.uncurry (fun t x => F (extend s i t (fun z => v z x)))) := by
  unfold Function.uncurry extend
  cases destination s i <;> dsimp only <;> fun_prop

theorem pair_int (a : Rates) (n : ℕ) (s : State)
    (F : Pair → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ w, F (scan a n s w) ∂law) = ∫⁻ w, F (old n s w) ∂draws a.rates := by
  induction n generalizing s F with
  | zero => simp [old,count,RenewableSelfRevision.Parent.elapsed,scan]
  | succ n ih =>
    have hx : ∀ᵐ w ∂draws a.rates, w 0 ∈ ⋃ i ∈ active s,win (active s) i := by
      filter_upwards [RenewableSelfRevision.Parent.regular a] with w hw
      obtain ⟨i,hi,h,_⟩ := hw 0 s
      exact mem_iUnion₂.mpr ⟨i,hi,h⟩
    have H := all a s
    simp only [←mem_preimage,preimage_iUnion] at H
    change ∀ᵐ w ∂draws a.rates, w ∈ (fun v : History => v 0) ⁻¹' (⋃ i ∈ active s,win (active s) i) at hx
    simp only [preimage_iUnion] at hx
    have hl : (active s : Set Channel).PairwiseDisjoint (fun i => root ⁻¹' piece a s i) :=
      fun i hi j hj hn => Disjoint.preimage root (cuts a s hi hj hn)
    have hr : (active s : Set Channel).PairwiseDisjoint
        (fun i => (fun w : History => w 0) ⁻¹' win (active s) i) :=
      fun i hi j hj hn => Disjoint.preimage _ (RenewableSelfRevision.Parent.disjoint (active s) hi hj hn)
    rw [←Measure.restrict_eq_self_of_ae_mem H,←Measure.restrict_eq_self_of_ae_mem hx,
      lintegral_biUnion_finset hl (fun i _ => root_meas (meas a s i)),
      lintegral_biUnion_finset hr (fun i _ => measurable_pi_apply _ (win_meas _ _))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h₁ := on_cut (x:=root) (y:=sub false) fst_sub (meas a s i)
      (show Measurable (fun x => clock x / rate a s) by fun_prop)
      _ (aux_meas (scan_meas a n) s i hf)
    have h₂ := on_cut (x:=fun w : History => w 0) (y:=rest) (restart a.rates)
      (win_meas (active s) i) (measurable_pi_apply i) _ (aux_meas (old_meas n) s i hf)
    refine Eq.trans (setLIntegral_congr_fun (root_meas (meas a s i)) ?_) (h₁.trans ?_)
    · intro w hw
      change pick a s (root w).2 = some i at hw
      simp only [scan,hw]
    refine Eq.trans ?_ (h₂.symm.trans (setLIntegral_congr_fun
      (measurable_pi_apply 0 (win_meas (active s) i)) ?_))
    · rw [equal_cell a s i hi]
      apply lintegral_congr
      intro t
      dsimp only [extend]
      cases destination s i with
      | none => simp
      | some z =>
        exact ih z (fun x => F ((if i = faithful then 1 else 0)+x.1,ENNReal.ofReal t+x.2))
          (by fun_prop)
    · intro w hw
      exact congrArg F (old_step n s hi hw).symm

end Population.Projection
