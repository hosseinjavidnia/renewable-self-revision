import RenewableSelfRevision.RobinPass.Chords

/-! Start below the ceiling, approach zero, run a long central segment,
return close to zero and move into the requested interior interval. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient LogConcave Service Upper MeasureTheory Filter Topology Set
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  {T w δ a b x : ℝ} {H : Set ℝ}

theorem mem_interval (hw : 0 < w) (z : Unit → ℝ) :
    z ∈ interval w ↔ 0 ≤ z () ∧ z () ≤ w := by
  constructor
  · intro h
    exact ⟨nonneg_of_mul_nonneg_right (h.1 ()) (inv_pos.mpr hw),
      by simpa using (inv_mul_le_iff₀ hw).mp (h.2 ())⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun _ => mul_nonneg (inv_pos.mpr hw).le h,
      fun _ => (inv_mul_le_iff₀ hw).mpr (by simpa)⟩

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] in
theorem episode_full (hw : 0 < w) (T : ℝ) :
    episode R D g T w 0 univ = fullMass R (interval w) D g T := by
  have he : admissible R T w 0 univ =
      continuousEvent (uses (resources R)) (region (interval w)) T default := by
    ext u
    constructor
    · intro h t ht
      exact (mem_interval hw _).mpr ⟨position_nn R 0 u ht.1,h.1 t ht⟩
    · intro h
      exact ⟨fun t ht => ((mem_interval hw _).mp (h t ht)).2,mem_univ _⟩
  rw [episode,reward,he,fullMass,sectionSup,ciSup_unique]
  rfl

omit [DecidableEq ι] [CompleteSpace E] in
theorem episode_upper (ht : 0 ≤ T) (hw : 0 < w) (hx : 0 ≤ x) (H : Set ℝ) :
    episode R D g T w x H ≤ fullMass R (interval w) D g T := by
  rw [← episode_full R D g hw T]
  exact episode_mono R D g x ht MeasurableSet.univ fun u h =>
    ⟨fun t hr => (position_mono R 0 u hx).trans (h.1 t hr),mem_univ _⟩

omit [DecidableEq ι] [CompleteSpace E] in
theorem central_lower (ht : 0 ≤ T) (hw : 0 < w-2*δ)
    (hx : x ∈ Icc 0 δ) :
    fullMass R (interval (w-2*δ)) D g T ≤
      episode R D g T w x (Icc 0 (w-δ)) := by
  rw [← episode_full R D g hw T]
  apply episode_mono R D g 0 ht measurableSet_Icc
  intro u h
  have hb (t : ℝ) (hr : t ∈ Icc 0 T) : position R x u t ≤ w-δ :=
    (position_offset R x u hx.1).trans (by linarith [h.1 t hr,hx.2])
  exact ⟨fun t hr => (hb t hr).trans (sub_le_self _ (hx.1.trans hx.2)),
    position_nn R x u ht,hb T (right_mem_Icc.mpr ht)⟩

theorem drain (hv : 0 < variance R D) (hd : 0 < δ) (hw : 0 < w-2*δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc 0 (w-δ),
      c ≤ episode R D g 1 w x (Icc 0 δ) := by
  obtain ⟨c,hc,h⟩ := tube_lower R D g hv (-w) hd
  refine ⟨c,hc,fun x hx => h _ _ _ measurableSet_Icc ?_⟩
  intro u hu
  constructor
  · intro t ht
    have hh := (follows_bounds R (x:=x) hu ht).2
    have hn : t * -w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
    refine hh.trans ?_
    rw [max_eq_left hn]
    exact add_le_of_le_sub_right (max_le (by linarith [hx.2]) (by linarith))
  · have hh := (follows_bounds R (x:=x) hu (right_mem_Icc.mpr zero_le_one)).2
    refine ⟨position_nn R _ _ zero_le_one,hh.trans ?_⟩
    rw [one_mul,max_eq_left (by linarith : -w ≤ 0)]
    exact add_le_of_le_sub_right (max_le (by linarith [hx.2]) (by linarith))

theorem lift_to (hv : 0 < variance R D) (hd : 0 < δ) (ha : 0 ≤ a)
    (hb : b ≤ w) (hab : 4*δ < b-a) (hH : MeasurableSet H) (hi : Ioo a b ⊆ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc 0 δ, c ≤ episode R D g 1 w x H := by
  let p := (a+b)/2
  obtain ⟨c,hc,h⟩ := tube_lower R D g hv p hd
  refine ⟨c,hc,fun x hx => h _ _ _ hH ?_⟩
  intro u hu
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : position R x u t < b := by
    have hp : 0 ≤ p := by unfold p; linarith
    have hl := mul_nonneg ht.1 hp
    have hu' := mul_le_of_le_one_left hp ht.2
    apply lt_of_le_of_lt (follows_bounds R (x:=x) hu ht).2
    rw [max_eq_right hl,max_eq_left (le_add_of_nonneg_left hx.1)]
    unfold p at *
    linarith [hx.2]
  have h1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨fun t ht => (hh t ht).le.trans hb,hi ⟨?_,hh 1 h1⟩⟩
  apply lt_of_lt_of_le _ (follows_bounds R (x:=x) hu h1).1
  unfold p
  linarith [hx.1]

end RenewableSelfRevision.RobinPass
