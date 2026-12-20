import RenewableSelfRevision.Verified.Parent.ParentTiming
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace RenewableSelfRevision.Parent
open HistoricalBasal.Repaired HistoricalBasal.Repaired.State Channel
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal Classical

abbrev Row := Channel → ℝ
abbrev History := Tape Channel
def holding (s : State) (x : Row) : ℝ := (active s).inf' (active_nonempty s) x

theorem holding_meas (s : State) : Measurable (holding s) := by
  haveI : Fintype Channel := ⟨every,by intro i;cases i <;> decide⟩
  exact (Continuous.finset_inf'_apply (f:=fun i (x : Row) => x i) (active_nonempty s)
    (fun i _ => continuous_apply i)).measurable

theorem holding_tail (a : Rates) (s : State) {t : ℝ} (ht : 0 ≤ t) :
    row a.rates {x | t < holding s x} =
      ENNReal.ofReal (exp (-total a.rates (active s) * t)) := by
  have he : {x | t < holding s x} =
      Set.pi (↑(active s) : Set Channel) (fun _ => Ioi t) := by
    ext x; exact Finset.lt_inf'_iff (f:=x) (a:=t) (active_nonempty s)
  rw [row,he,Measure.infinitePi_pi _ (t:=fun _ => Ioi t) (fun _ _ => measurableSet_Ioi)]
  simp_rw [clocks,tail (Subtype.property (a.rates _)) ht]
  rw [total,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib,Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)).symm

theorem holding_mean (a : Rates) (s : State) :
    (∫⁻ w, ENNReal.ofReal (holding s (w 0)) ∂draws a.rates) =
      ENNReal.ofReal (1/total a.rates (active s)) := by
  have hn : 0 ≤ᵐ[row a.rates] holding s := by
    filter_upwards [row_regular a.rates (active_nonempty s)] with x hx
    obtain ⟨i,hi,hw,hp⟩ := hx
    apply Finset.le_inf'
    intro j hj
    by_cases h : j=i
    · exact h.symm ▸ hp.le
    · exact hp.le.trans (hw j hj h).le
  have he := (measurePreserving_eval_infinitePi (fun _ : ℕ => row a.rates) 0).lintegral_comp
    (holding_meas s).ennreal_ofReal
  have hR := total_pos a.rates (active_nonempty s)
  refine he.trans ?_
  rw [lintegral_eq_lintegral_meas_lt _ hn (holding_meas s).aemeasurable]
  have hi := exp_neg_integrableOn_Ioi 0 hR
  trans ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-total a.rates (active s) * t))
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact holding_tail a s (le_of_lt ht)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi
       (Eventually.of_forall (fun _ => (exp_pos _).le)),
      integral_exp_mul_Ioi (neg_neg_of_pos hR)]
    simp

/-- The suffix after one enabled jump, with ties stopped. Only one
strict-winner cell can contribute. -/
def later (v : State → History → ℝ≥0∞) (s : State) (i : Channel) (w : History) : ℝ≥0∞ :=
  match destination s i with
  | none => 0
  | some t => v t w

def suffix (v : State → History → ℝ≥0∞) (s : State) (w : History) :=
  ∑ i ∈ active s, if w 0 ∈ win (active s) i then later v s i (rest w) else 0

theorem suffix_meas {v : State → History → ℝ≥0∞} (hv : ∀ s, Measurable (v s)) (s : State) :
    Measurable (suffix v s) := by
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite ((measurable_pi_apply 0) (win_meas (active s) i)) _ measurable_const
  unfold later
  cases destination s i with
  | none => exact measurable_const
  | some t => exact (hv t).comp rest_meas

theorem suffix_win (v : State → History → ℝ≥0∞) {s : State} {i : Channel} (hi : i ∈ active s)
    {w : History} (hw : w 0 ∈ win (active s) i) :
    suffix v s w = later v s i (rest w) := by
  rw [suffix,Finset.sum_eq_single_of_mem i hi]
  · exact if_pos hw
  · intro j hj hji
    exact if_neg (fun hx => Set.disjoint_left.mp (disjoint (active s) hj hi hji) hx hw)

theorem suffix_tied (v : State → History → ℝ≥0∞) {s : State} {w : History}
    (h : ¬∃ i ∈ active s, w 0 ∈ win (active s) i) : suffix v s w = 0 :=
  Finset.sum_eq_zero (fun i hi => if_neg (fun hx => h ⟨i,hi,hx⟩))

/-- Elapsed time for at most n jumps, with a bookkeeping amount c
only if the process is still alive after jump n. -/
def elapsed (c : ℝ≥0∞) : ℕ → State → History → ℝ≥0∞
  | 0, _, _ => c
  | n+1, s, w => ENNReal.ofReal (holding s (w 0)) + suffix (elapsed c n) s w

def lifetime (s : State) (w : History) := ⨆ n, elapsed 0 n s w

theorem elapsed_meas (c : ℝ≥0∞) (n : ℕ) (s : State) : Measurable (elapsed c n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((holding_meas s).ennreal_ofReal.comp (measurable_pi_apply 0)).add (suffix_meas ih s)

def continuing (s : State) := (active s).filter fun i => (destination s i).isSome

theorem continuing_sum (a : Rates) (s : State) :
    total a.rates (continuing s) + (a.δ+a.ρ) = total a.rates (active s) := by
  cases s <;> simp [total,continuing,Finset.sum_filter,active,destination,Rates.rates] <;> ring

def remaining (a : Rates) := ENNReal.ofReal (1/(a.δ+a.ρ))

theorem suffix_mean (a : Rates) {v : State → History → ℝ≥0∞}
    (hv : ∀ s, Measurable (v s)) (h : ∀ s, (∫⁻ w, v s w ∂draws a.rates) = remaining a)
    (s : State) :
    (∫⁻ w, suffix v s w ∂draws a.rates) =
      ENNReal.ofReal (total a.rates (continuing s) / total a.rates (active s)) * remaining a := by
  have hp := total_pos a.rates (active_nonempty s)
  rw [decompose a.rates (active_nonempty s) (suffix_meas hv s) (later v s)
    (fun _ hi _ hw => suffix_win v hi hw)]
  have he : ENNReal.ofReal (total a.rates (continuing s) / total a.rates (active s)) =
      ∑ i ∈ continuing s, ENNReal.ofReal ((a.rates i).1 / total a.rates (active s)) := by
    rw [total,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => (div_pos (a.rates i).2 hp).le)]
  rw [he,Finset.sum_mul,continuing,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold later
  cases destination s i <;> simp [h]

theorem compensated (a : Rates) (n : ℕ) (s : State) :
    (∫⁻ w, elapsed (remaining a) n s w ∂draws a.rates) = remaining a := by
  induction n generalizing s with
  | zero => simp [elapsed]
  | succ n ih =>
    have hp := total_pos a.rates (active_nonempty s)
    have hl := add_pos a.hδ a.hρ
    have hc : 0 ≤ total a.rates (continuing s) :=
      Finset.sum_nonneg fun i _ => (a.rates i).2.le
    simp only [elapsed]
    have hh : Measurable (fun w : History => ENNReal.ofReal (holding s (w 0))) :=
      ((holding_meas s).comp (measurable_pi_apply 0)).ennreal_ofReal
    rw [lintegral_add_left hh,
      holding_mean,suffix_mean a (elapsed_meas _ _) ih,remaining,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    linarith [continuing_sum a s]

theorem suffix_mono {u v : State → History → ℝ≥0∞} (h : u ≤ v) :
    suffix u ≤ suffix v := by
  intro s w
  unfold suffix
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · unfold later
    cases destination s i with
    | none => exact le_rfl
    | some t => exact h t _
  · exact le_rfl

theorem monotone : Monotone (elapsed 0) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ _ => bot_le
  | succ n ih =>
    intro s w
    exact add_le_add le_rfl (suffix_mono ih s w)

theorem sandwich (c : ℝ≥0∞) (n : ℕ) (s : State) (w : History) :
    elapsed 0 n s w ≤ elapsed c n s w ∧ elapsed c n s w ≤ elapsed 0 n s w + c := by
  induction n generalizing s w with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,elapsed,add_assoc]
    by_cases h : ∃ i ∈ active s, w 0 ∈ win (active s) i
    · obtain ⟨i,hi,hw⟩ := h
      rw [suffix_win _ hi hw,suffix_win _ hi hw]
      unfold later
      cases destination s i with
      | none => simp
      | some t =>
        exact ⟨add_le_add le_rfl (ih t (rest w)).1,add_le_add le_rfl (ih t (rest w)).2⟩
    · simp [suffix_tied _ h]

theorem vanish (c : ℝ≥0∞) (n : ℕ) (s : State) (w : History) (h : ¬ survives n s w) :
    elapsed c n s w = elapsed 0 n s w := by
  induction n generalizing s w with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [elapsed,elapsed]
    by_cases hm : ∃ i ∈ active s, w 0 ∈ win (active s) i
    · obtain ⟨i,hi,hw⟩ := hm
      rw [suffix_win _ hi hw,suffix_win _ hi hw]
      unfold later
      cases he : destination s i with
      | none => rfl
      | some t =>
        exact congrArg (_ + ·) (ih t (rest w) (fun hg => h ⟨i,hi,hw,t,he,hg⟩))
    · rw [suffix_tied _ hm,suffix_tied _ hm]

theorem lifetime_bound (a : Rates) (s : State) :
    (∫⁻ w, lifetime s w ∂draws a.rates) ≤ remaining a := by
  unfold lifetime
  rw [lintegral_iSup (fun n => elapsed_meas 0 n s) (fun _ _ h => monotone h s)]
  apply iSup_le
  intro n
  exact (lintegral_mono (fun w => (sandwich (remaining a) n s w).1)).trans_eq (compensated a n s)

theorem lifetime_mean (a : Rates) (s : State) :
    (∫⁻ w, lifetime s w ∂draws a.rates) = ENNReal.ofReal (1/(a.δ+a.ρ)) := by
  have hm : Measurable (lifetime s) := Measurable.iSup fun n => elapsed_meas 0 n s
  have hf : (∫⁻ w, lifetime s w + remaining a ∂draws a.rates) ≠ ⊤ := by
    rw [lintegral_add_left hm,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lifetime_bound a s),ENNReal.ofReal_ne_top⟩
  have ht : ∀ᵐ w ∂draws a.rates, Tendsto (fun n => elapsed (remaining a) n s w) atTop
      (𝓝 (lifetime s w)) := by
    filter_upwards [terminates a] with w hw
    obtain ⟨n,hn⟩ := hw
    refine (tendsto_atTop_iSup (f:=fun m => elapsed 0 m s w)
      (fun _ _ h => monotone h s w)).congr' ?_
    filter_upwards [eventually_ge_atTop (n+1)] with m h
    exact (vanish _ m s w (fun he => (hn s).1 (stop_later h s w he))).symm
  have hh := tendsto_lintegral_of_dominated_convergence (fun w => lifetime s w + remaining a)
    (fun n => elapsed_meas (remaining a) n s)
    (fun n => Eventually.of_forall fun w => (sandwich _ n s w).2.trans
      (add_le_add (le_iSup (fun m => elapsed 0 m s w) n) le_rfl)) hf ht
  simp_rw [compensated] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

/-- Both variables are functions of one and the same clock history. -/
theorem one_parent (a : Rates) :
    (∫⁻ w, offspring (stream intact w) ∂draws a.rates) =
      ENNReal.ofReal (value a.q a.u a.r a.d (a.δ+a.ρ) a.b) ∧
    (∫⁻ w, lifetime intact w ∂draws a.rates) = ENNReal.ofReal (1/(a.δ+a.ρ)) ∧
    (∫⁻ w, lifetime intact w ∂draws a.rates) ≠ ⊤ := by
  have hm : Measurable offspring := Measurable.iSup count_meas
  refine ⟨?_,lifetime_mean a intact,by rw [lifetime_mean];exact ENNReal.ofReal_ne_top⟩
  exact (lintegral_map hm (stream_meas intact)).symm.trans (mean a)

end RenewableSelfRevision.Parent
