import RenewableSelfRevision.Wiener.Tilt

/-! Terminal tilting translates the stopped law, hence every measurable
finite-window event. No topological regularity of its boundary is required. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)

theorem tilt_stopped (g : E →L[ℝ] ℝ) (T : ℝ≥0) :
    (tilt L g T).map (stopped T) = (law L).map (stopped T ∘ shift (drift L g)) := by
  apply RenewableSelfRevision.Levy.ext_paths_finset
  intro S
  let n := S.card
  let t (i : ℕ) := if i ≤ n then min (grid S i) T else T
  have ht : Monotone t := by
    intro i j h
    unfold t
    split_ifs with a b
    · exact min_le_min_right _ (grid_mono S h)
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  have h0 : t 0 = 0 := by simp [t,grid]
  have endT : t (n+1) = T := by simp [t]
  have eq := tilt_deltas L ht h0 (n+1) g
  rw [endT] at eq
  obtain ⟨F,hF,e⟩ := rebuild (E:=E) S
  let G (y : Fin (n+1) → E) := F (fun i => y i.castSucc)
  have mG : Measurable G := hF.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have r (w : C(ℝ≥0,E)) (hw : w 0 = 0) :
      G (deltas t (n+1) w) = fun s : S => stopped T w s.val := by
    have h : (fun i : Fin n => deltas t (n+1) w i.castSucc) =
        deltas (grid S) n (stopped T w) := by
      funext i
      simp only [deltas,t,Fin.coe_castSucc,if_pos (Nat.le_of_lt i.isLt),
        if_pos (show i.val+1 ≤ n from i.isLt)]
      rfl
    unfold G
    rw [h]
    exact funext (e (stopped T w) (by simp [stopped,hw]))
  have ev : Measurable (fun (w : C(ℝ≥0,E)) (s : S) => w s.val) :=
    measurable_pi_iff.mpr fun _ => eval_measurable _
  rw [Measure.map_map ev (stopped_measurable _),
    Measure.map_map ev ((stopped_measurable _).comp (shift_measurable _))]
  calc
    _ = ((tilt L g T).map (deltas t (n+1))).map G := by
      rw [Measure.map_map mG (deltas_measurable ..)]
      refine Measure.map_congr ?_
      filter_upwards [tilt_zero L g T] with w hw
      exact (r w hw).symm
    _ = ((law L).map (deltas t (n+1) ∘ shift (drift L g))).map G := by rw [eq]
    _ = _ := by
      rw [Measure.map_map mG ((deltas_measurable ..).comp (shift_measurable _))]
      refine Measure.map_congr ?_
      filter_upwards [starts_zero L] with w hw
      exact r (shift (drift L g) w) (by rw [shift_zero,hw])

omit [CompleteSpace E] in
theorem weight_mass (g : E →L[ℝ] ℝ) (T : ℝ≥0) (A : Set C(ℝ≥0,E)) :
    (∫ w in A, Real.exp (g (w T)) ∂law L) =
      Real.exp ((T:ℝ)*(energy L g:ℝ)/2) * (tilt L g T).real A := by
  rw [Measure.real,tilt,tilted_apply_eq_ofReal_integral,weight_moment,integral_div,
    ENNReal.toReal_ofReal, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  exact div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le

theorem weight_stopped (g : E →L[ℝ] ℝ) (T : ℝ≥0)
    {A : Set C(ℝ≥0,E)} (hA : MeasurableSet A) :
    (∫ w in stopped T ⁻¹' A, Real.exp (g (w T)) ∂law L) =
      Real.exp ((T:ℝ)*(energy L g:ℝ)/2) *
        (law L).real ((stopped T ∘ shift (drift L g)) ⁻¹' A) := by
  rw [weight_mass, Measure.real, ← Measure.map_apply (stopped_measurable _) hA,
    tilt_stopped, Measure.map_apply ((stopped_measurable _).comp (shift_measurable _)) hA]
  rfl

theorem tilt_window (g : E →L[ℝ] ℝ) (T : ℝ≥0) :
    (tilt L g T).map (restrictPath T) =
      (law L).map (restrictPath T ∘ shift (drift L g)) := by
  have e : restrictPath (E:=E) T ∘ stopped T = restrictPath T := by
    funext w
    ext t
    have h : timePoint t ≤ T := NNReal.coe_le_coe.mp t.property.2
    simp [restrictPath,stopped,min_eq_left h]
  have eq := congrArg (Measure.map (restrictPath (E:=E) T)) (tilt_stopped L g T)
  rw [Measure.map_map (restrictPath_measurable _) (stopped_measurable _),
    Measure.map_map (restrictPath_measurable _)
      ((stopped_measurable _).comp (shift_measurable _)),
    ← Function.comp_assoc,e] at eq
  exact eq

theorem weight_window (g : E →L[ℝ] ℝ) (T : ℝ≥0)
    {A : Set C(Time T,E)} (hA : MeasurableSet A) :
    (∫ w in restrictPath T ⁻¹' A, Real.exp (g (w T)) ∂law L) =
      Real.exp ((T:ℝ)*(energy L g:ℝ)/2) *
        (law L).real ((restrictPath T ∘ shift (drift L g)) ⁻¹' A) := by
  rw [weight_mass, Measure.real, ← Measure.map_apply (restrictPath_measurable _) hA,
    tilt_window, Measure.map_apply ((restrictPath_measurable _).comp (shift_measurable _)) hA]
  rfl

end RenewableSelfRevision.Wiener
