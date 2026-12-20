import RenewableSelfRevision.HistoricalFieldForward.Entry

/-! Counting observed phase changes by rational witnesses. Adjacent jumps
are separated by a strictly positive holding interval. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Counter
open HistoricalFieldPaths
variable {I : Type*}

def chain (p : ℝ → I) : ℕ → ℚ → Prop
  | 0, _ => True
  | n+1, q => ∃ r : ℚ, r < q ∧ chain p n r ∧ p r ≠ p q

def exactAt (p : ℝ → I) (s : ℝ) (n : ℕ) :=
  (∀ r : ℚ, (r:ℝ) ≥ s → p r = p s) ∧
  (∀ k q, chain p k q → k ≤ n) ∧
  (∀ k ≤ n, ∀ q : ℚ, s ≤ q → chain p k q)

open Classical in
def count (p : ℝ → I) := limsup (fun N => ∑ i ∈ Finset.range N,
  if ∃ q, chain p (i+1) q then (1:ℝ) else 0) atTop

theorem meas [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] : Measurable (count (I:=I)) := by
  classical
  have hm (n : ℕ) (q : ℚ) : MeasurableSet {p : ℝ → I | chain p n q} := by
    induction n generalizing q with
    | zero => simp [chain]
    | succ n ih =>
      simp only [chain,setOf_exists]
      apply MeasurableSet.iUnion
      intro r
      by_cases h : r < q
      · simp only [h,true_and]
        have hh : MeasurableSet (Set.diagonal I) := (Set.toFinite _).measurableSet
        have he : Measurable (fun p : ℝ → I => (p r,p q)) :=
          (measurable_pi_apply _).prodMk (measurable_pi_apply _)
        exact (ih r).inter (he hh).compl
      simp [h]
  unfold count
  apply Measurable.limsup
  intro N
  refine Finset.measurable_fun_sum _ (fun i _ => Measurable.ite ?_ measurable_const measurable_const)
  rw [setOf_exists]
  exact MeasurableSet.iUnion (hm _)

theorem value {p : ℝ → I} {s : ℝ} {n : ℕ} (h : exactAt p s n) : count p = n := by
  classical
  have he (i) : (∃ q, chain p (i+1) q) ↔ i < n := by
    refine ⟨fun ⟨q,hq⟩ => h.2.1 _ _ hq,fun hi => ?_⟩
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (show s < s+1 by linarith)
    exact ⟨q,h.2.2 _ hi q hq.le⟩
  apply Tendsto.limsup_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  simp only [he]
  have e : (Finset.range N).filter (fun i => i < n) = Finset.range n := by
    ext i; simp;omega
  rw [← Finset.sum_filter,e]
  simp

theorem constant (i : I) : exactAt (fun _ => i) 0 0 := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro k q h
    cases k <;> simp [chain] at *
  intro k hk q _
  rw [show k = 0 by omega]
  exact trivial

theorem agree {p r : ℝ → I} {t : ℝ} (h : ∀ u < t, p u = r u)
    {k : ℕ} {q : ℚ} (hq : (q:ℝ) < t) : chain p k q ↔ chain r k q := by
  induction k generalizing q with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,chain,h q hq]
    apply exists_congr
    intro w
    by_cases hw : w < q
    · have he : (w:ℝ) < t := lt_trans (by exact_mod_cast hw) hq
      rw [ih he,h w he]
    simp [hw]

theorem append {p r : ℝ → I} {s t : ℝ} {n : ℕ} (h : exactAt p s n) (ht : s < t)
    (he : ∀ u < t, r u = p u) (hp : ∀ u ≥ t, r u = r t) (hn : r t ≠ p s) :
    exactAt r t (n+1) := by
  refine ⟨fun u => hp u,?_,?_⟩
  · intro k q hk
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨w,hw,hc,hd⟩ := hk
      have hw' : (w:ℝ) < t := by
        by_contra! h'
        exact hd ((hp w h').trans (hp q (h'.trans (by exact_mod_cast hw.le))).symm)
      exact Nat.succ_le_succ (h.2.1 _ _ ((agree he hw').mp hc))
  intro k hk q hq
  cases k with
  | zero => exact trivial
  | succ k =>
    obtain ⟨w,hw,hw'⟩ := exists_rat_btwn ht
    refine ⟨w,by exact_mod_cast hw'.trans_le hq,(agree he hw').mpr
      (h.2.2 k (Nat.le_of_succ_le_succ hk) w hw.le),?_⟩
    rw [he w hw',h.1 w hw.le,hp q hq]
    exact hn.symm

end Counter

end RenewableSelfRevision.HistoricalFieldForward
