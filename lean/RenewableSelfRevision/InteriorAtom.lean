import RenewableSelfRevision.RobinPass.Endpoint

/-!
For a positive scalar target the terminal reflected position is strictly
increasing under an increase in the driving slope whenever the lower
trajectory is already positive. Distinct added slopes therefore yield
disjoint level events. Equivalence of each finite-window linear shift of
Wiener measure along this direction precludes a positive atom.

This argument concerns the unconstrained position before killing. The same
null event dominates a killed, conditioned or terminally weighted observation.
It says nothing about a cemetery atom.
-/
noncomputable section
namespace RenewableSelfRevision.InteriorAtom
open Wiener Coefficient RobinPass MeasureTheory Set
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E)
    {T : ℝ} (ht : 0 < T) (x : ℝ)

def readout (ht : 0 < T) (x : ℝ) (u : C(Time T,E)) :=
  reflectionAt (fun _ => x) (project R T u) (lastTime ht.le) ()

theorem readout_continuous : Continuous (readout R ht x) :=
  (reflection_lipschitz (fun _ => x) (lastTime ht.le) ()).continuous.comp
    (project_continuous R T)

theorem direction (a : ℝ) :
    R (drift D (a • (coordinate.comp R))) () = a * variance R D := by
  change (coordinate.comp R) (drift D (a • (coordinate.comp R))) = _
  rw [drift_eval,variance,energy_real,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]

theorem strict (u : C(Time T,E)) {m n : E} (h : R m () < R n ())
    (hp : 0 < readout R ht x (translate T m u)) :
    readout R ht x (translate T m u) < readout R ht x (translate T n u) := by
  let t := lastTime ht.le
  let f (z : E) := project R T (translate T z u)
  let A (z : E) := Set.range (fun s : Set.Iic t => f z s.val ())
  have eval (z : E) (s : Time T) : f z s () = R (u s) () + (s:ℝ) * R z () := by
    simp [f,project,translate,restrictPath,line,timePoint]
  have tail : IsCompact (A m) := by
    letI : CompactSpace (Set.Iic t) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
    exact isCompact_range (by fun_prop)
  have hc : IsCompact (insert (x + f m t ()) ((fun r => f m t () - r) '' A m)) :=
    (tail.image (continuous_const.sub continuous_id)).insert _
  have mem := hc.sSup_mem (insert_nonempty _ _)
  change readout R ht x (translate T m u) ∈ _ at mem
  have b := reflected_bounds (prefix_bounded (f n) t ()) x (f n t ())
  change _ < reflected x (f n t ()) (A n)
  rcases mem with e | ⟨_,⟨s,rfl⟩,e⟩
  · rw [e]
    apply lt_of_lt_of_le _ b.1
    rw [eval,eval]
    exact add_lt_add_left (add_lt_add_left (mul_lt_mul_of_pos_left h ht) _) _
  · change f m t () - f m s.val () = _ at e
    have hs : (s.val:ℝ) < T := by
      refine lt_of_le_of_ne s.val.property.2 fun he => ?_
      have eq : s.val = t := Subtype.ext he
      rw [eq,sub_self] at e
      exact hp.ne e
    rw [← e]
    apply lt_of_lt_of_le _ (b.2 _ ⟨s,rfl⟩)
    change f m t () - f m s.val () < f n t () - f n s.val ()
    rw [eval,eval,eval,eval]
    have et : (t:ℝ) = T := rfl
    rw [et]
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr h)]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {y : ℝ}

theorem window_null (hv : 0 < variance R D) (hy : 0 < y) :
    window D T {u | readout R ht x u = y} = 0 := by
  let A := {u | readout R ht x u = y}
  have hm : MeasurableSet A := (isClosed_eq (readout_continuous R ht x) continuous_const).measurableSet
  let g (a : ℝ) := a • (coordinate.comp R)
  let B (a : ℝ) := translate T (drift D (g a)) ⁻¹' A
  have disj {a b : ℝ} (h : a < b) : Disjoint (B a) (B b) := by
    rw [Set.disjoint_left]
    intro u ha hb
    change readout R ht x (translate T (drift D (g a)) u) = y at ha
    change readout R ht x (translate T (drift D (g b)) u) = y at hb
    have d : R (drift D (g a)) () < R (drift D (g b)) () := by
      simp only [g,direction]
      exact mul_lt_mul_of_pos_right h hv
    have hlt := strict R ht x u d (ha.symm ▸ hy)
    exact (ne_of_lt hlt) (ha.trans hb.symm)
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := window D T) (As := B)
    (fun a => translate_measurable T _ hm)
    (fun i j h => (lt_or_gt_of_ne h).elim (fun h => disj h) (fun h => (disj h).symm))
  by_contra hn
  have ha : 0 < window D T A := pos_of_ne_zero hn
  apply Set.not_countable_univ (α := ℝ)
  refine hcount.mono fun a _ => ?_
  have hi := (terminal_integrable D ht.le (g a)).integrableOn (s := A)
  have hp : 0 < ∫ u in A, terminalWeight ht.le (g a) u ∂window D T := by
    rw [integral_pos_iff_support_of_nonneg (f := terminalWeight ht.le (g a)) (fun _ => (Real.exp_pos _).le) hi]
    have he : Function.support (terminalWeight ht.le (g a)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rwa [he,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [terminal_event D ht.le (g a) hm] at hp
  change 0 < window D T (B a)
  exact pos_of_ne_zero fun he => hp.ne' (by rw [show (window D T).real
    (translate T (drift D (g a)) ⁻¹' A) = 0 from (measureReal_eq_zero_iff).mpr he,mul_zero])


/-- The nonzero-variance coordinate can realize every real drift in this form. -/
theorem drifted_window_null (hv : 0 < variance R D) (hy : 0 < y) (g : E →L[ℝ] ℝ) :
    window D T {u | readout R ht x (translate T (drift D g) u) = y} = 0 := by
  let A := {u | readout R ht x u = y}
  have hm : MeasurableSet A := (isClosed_eq (readout_continuous R ht x) continuous_const).measurableSet
  have he := terminal_event D ht.le g hm
  rw [setIntegral_measure_zero _ (window_null R D ht x hv hy)] at he
  exact (measureReal_eq_zero_iff).mp ((mul_eq_zero.mp he.symm).resolve_left (Real.exp_pos _).ne')

include ht

/-- Unstopped reflected position, without imposing survival. -/
theorem position_null (hv : 0 < variance R D) (hy : 0 < y) :
    law D {u | position R x u T = y} = 0 := by
  let A := {u | readout R ht x u = y}
  have hm : MeasurableSet A := (isClosed_eq (readout_continuous R ht x) continuous_const).measurableSet
  have he : {u | position R x u T = y} = Join.centered T ⁻¹' A := by
    ext u
    exact iff_of_eq (congrArg (· = y) (position_window R x u (lastTime ht.le)))
  rw [he,(Join.centered_law D T).measure_preimage hm.nullMeasurableSet]
  exact window_null R D ht x hv hy

/-- Killed subprobability, without adding a cemetery mass to any positive level. -/
theorem killed_position_null (hv : 0 < variance R D) (hy : 0 < y) (w : ℝ) :
    law D (admissible R T w x {y}) = 0 :=
  measure_mono_null (fun _ h => h.2) (position_null R D ht x hv hy)

/-- In particular, the killed observation at any terminal price has no interior atoms. -/
theorem episode_singleton (hv : 0 < variance R D) (hy : 0 < y) (g : E →L[ℝ] ℝ) (w : ℝ) :
    episode R D g T w x {y} = 0 := by
  rw [episode,reward,integral_indicator (admissible_measurable R x ht.le (measurableSet_singleton y))]
  exact setIntegral_measure_zero _ (killed_position_null R D ht x hv hy w)

end RenewableSelfRevision.InteriorAtom

