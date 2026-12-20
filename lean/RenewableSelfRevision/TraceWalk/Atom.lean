import RenewableSelfRevision.TraceWalk.Boundary
import RenewableSelfRevision.TraceWalk.Diagonal

/-! No atom at a strictly positive face distance at a positive time,
with no smoothness assumption on the absorbing set. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x} (t : Time T) (i : ι) {ε : ℝ} (he : 0 < ε) (ht : 0 < t.val)

def level (x : ι → ℝ) (t : Time T) (i : ι) (ε : ℝ) :=
  {w : C(Time T,ι → ℝ) | Wiener.reflectionAt x w t i = ε}

include he ht in
theorem level_disjoint :
    Pairwise (Function.onFun Disjoint (fun r => raised T r ⁻¹' level x t i ε)) := by
  suffices hh : ∀ a b : ℝ, a < b → Disjoint (raised T a ⁻¹' level x t i ε)
      (raised T b ⁻¹' level x t i ε) by
    intro a b h
    exact h.lt_or_gt.elim (hh a b) (fun h => (hh b a h).symm)
  intro a b h
  apply Set.disjoint_left.mpr
  intro w ha hb
  obtain ⟨δ,hd,hδ⟩ := near (y:=raised T a w) (half_pos he)
  have hh := shallow_late (x:=x) (y:=raised T a w) (z:=raised T b w) (δ:=min δ t.val)
    (γ:=ε) (sub_pos.mpr h) (fun t i => by rw [raised_eval,raised_eval]; ring)
    (fun t s hs h => hδ t s hs (h.trans_le (min_le_left _ _))) t (min_le_right _ _) i
  change Wiener.reflectionAt x (raised T a w) t i = ε at ha
  change Wiener.reflectionAt x (raised T b w) t i = ε at hb
  rw [ha,hb] at hh
  exact hh.not_gt (max_lt (half_lt_self he)
    (sub_lt_self _ (mul_pos (sub_pos.mpr h) (lt_min hd ht))))

include he ht in
theorem level_null (hD : Diagonal v D) (hv : ∀ i, 0 < v i) :
    Wiener.window D T (level x t i ε) = 0 := by
  let A (r : ℝ) := raised T r ⁻¹' level x t i ε
  have hA (r) : MeasurableSet (A r) :=
    (measurableSet_eq_fun ((Wiener.reflection_lipschitz x t i).continuous.measurable)
      measurable_const).preimage (Wiener.translate_measurable _ _)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=Wiener.window D T) hA
    (level_disjoint t i he ht)
  obtain ⟨r,hr⟩ : ∃ r, Wiener.window D T (A r) = 0 := by
    by_contra! h
    exact Set.not_countable_univ (α:=ℝ) (hc.mono fun r _ => bot_lt_iff_ne_bot.mpr (h r))
  let g := rate v (fun _ => -r)
  have hT := ht.le.trans t.property.2
  have hh := Wiener.terminal_event D hT g (hA r)
  have hp : Wiener.translate T (Wiener.drift D g) ⁻¹' A r = level x t i ε := by
    rw [show Wiener.drift D g = fun _ => -r from rate_drift v _ D hD hv]
    ext w
    have hu : raised T r (raised T (-r) w) = w := by
      ext t i
      rw [raised_eval,raised_eval]
      ring
    exact Iff.of_eq (congrArg (· ∈ level x t i ε) hu)
  rw [hp,setIntegral_measure_zero _ hr] at hh
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    ((mul_eq_zero.mp hh.symm).resolve_left (Real.exp_pos _).ne')



end RenewableSelfRevision.TraceWalk
