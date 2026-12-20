import RenewableSelfRevision.Verified.Parent.ParentStream

/-! Any continuing enabled clocks can be retained across a jump. Their
residuals are independent of the winner and waiting time. The same parent
also reaches a fatal channel after finitely many jumps almost surely. -/
noncomputable section
namespace RenewableSelfRevision.Parent
open HistoricalBasal.Repaired HistoricalBasal.Repaired.State Channel
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Classical

theorem positive_clock {a : ℝ} (ha : 0 < a) :
    ∀ᵐ t ∂expMeasure a, 0 < t := by
  haveI := isProbabilityMeasure_expMeasure ha
  rw [ae_iff]
  change expMeasure a (Ioi 0)ᶜ = 0
  rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),tail ha le_rfl]
  simp

/-- One clock conditioned on running past t has its original residual law. -/
theorem memory {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ((expMeasure a).restrict (Ioi t)).map (fun x => x-t) =
      expMeasure a (Ioi t) • expMeasure a := by
  haveI := isProbabilityMeasure_expMeasure ha
  apply Measure.ext_of_Iic
  intro y
  have hm : Measurable (fun x : ℝ => x-t) := measurable_id.sub measurable_const
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply,smul_eq_mul]
  by_cases hy : 0 ≤ y
  · have he : (fun x => x-t) ⁻¹' Iic y ∩ Ioi t = Ioi t \ Ioi (t+y) := by
      ext x; simp [add_comm t y,and_comm]
    rw [he,measure_diff (Ioi_subset_Ioi (le_add_of_nonneg_right hy))
        measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),←compl_Ioi,
        measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,
        ENNReal.mul_sub (fun _ _ => measure_ne_top _ _),mul_one,
        tail ha ht,tail ha hy,tail ha (add_nonneg ht hy),
        ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,mul_add,neg_add]
  · have he : (fun x => x-t) ⁻¹' Iic y ∩ Ioi t = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Ioi,mem_empty_iff_false,iff_false]
      rintro ⟨hl,hh⟩;linarith
    have hz : expMeasure a (Iic y) = 0 := by
      apply measure_mono_null (Iic_subset_Iic.mpr (le_of_not_ge hy))
      simpa only [ae_iff,not_lt, show {x : ℝ | x ≤ 0} = Iic 0 from rfl] using positive_clock ha
    rw [he,measure_empty,hz,mul_zero]

variable {J : Type*}

def retain (B : Set ℝ) (D : J → Set ℝ) :=
  beats J B ∩ {z : ℝ × (J → ℝ) | ∀ j, z.2 j - z.1 ∈ D j}

theorem retain_meas [Fintype J] {B : Set ℝ} (hB : MeasurableSet B)
    {D : J → Set ℝ} (hD : ∀ j, MeasurableSet (D j)) :
    MeasurableSet (retain B D) := by
  refine (beats_meas hB).inter ?_
  rw [setOf_forall]
  have hm (j : J) : Measurable (fun z : ℝ × (J → ℝ) => z.2 j - z.1) := by fun_prop
  exact MeasurableSet.iInter fun j => hm j (hD j)

theorem residual_mass [Fintype J] (r : Rate J) {B : Set ℝ}
    {D : J → Set ℝ} (hD : ∀ j, MeasurableSet (D j)) {t : ℝ} (ht : 0 ≤ t) :
    row r (Prod.mk t ⁻¹' retain B D) =
      row r (Prod.mk t ⁻¹' beats J B) * ∏ j, clocks r j (D j) := by
  by_cases hb : t ∈ B
  · have he : Prod.mk t ⁻¹' retain B D =
        Set.pi univ (fun j => (fun x => x-t) ⁻¹' D j ∩ Ioi t) := by
      ext w
      simp [retain,beats,hb,forall_and,and_comm]
    have he' : Prod.mk t ⁻¹' beats J B = Set.pi univ (fun _ : J => Ioi t) := by
      ext w; simp [beats,hb]
    rw [he,he',row,Measure.infinitePi_eq_pi,Measure.pi_pi,Measure.pi_pi,
      ←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hm : Measurable (fun x : ℝ => x-t) := measurable_id.sub measurable_const
    have hw := congrArg (fun m : Measure ℝ => m (D j)) (memory (r j).2 ht)
    dsimp only at hw
    rw [Measure.map_apply hm (hD j),Measure.restrict_apply (hm (hD j)),
      Measure.smul_apply,smul_eq_mul] at hw
    exact hw
  · have he : Prod.mk t ⁻¹' beats J B = ∅ := by ext w; simp [beats,hb]
    simp [retain,he]

theorem fresh [Fintype J] (r : Rate J) {a : ℝ} (ha : 0 < a) {B : Set ℝ} (hB : MeasurableSet B)
    {D : J → Set ℝ} (hD : ∀ j, MeasurableSet (D j)) :
    ((expMeasure a).prod (row r)) (retain B D) =
      ((expMeasure a).prod (row r)) (beats J B) * ∏ j, clocks r j (D j) := by
  rw [Measure.prod_apply (retain_meas hB hD),Measure.prod_apply (beats_meas hB),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (ν:=row r) (beats_meas hB))]
  apply lintegral_congr_ae
  filter_upwards [positive_clock ha] with t ht
  exact residual_mass r hD ht.le

/-- All losing enabled clocks, after subtracting the winning time, retain
their independent exponential laws, also conditional on the winning channel
and any measurable range of the winning time. -/
theorem residual (r : Rate J) {A : Finset J} {i : J} (hi : i ∈ A)
    {B : Set ℝ} (hB : MeasurableSet B)
    {D : A.erase i → Set ℝ} (hD : ∀ j, MeasurableSet (D j)) :
    row r ((win A i ∩ {w | w i ∈ B}) ∩ {w | ∀ j : A.erase i, w j.val - w i ∈ D j}) =
      ENNReal.ofReal ((r i).1 / total r A) * expMeasure (total r A) B *
        ∏ j : A.erase i, clocks r j.val (D j) := by
  rw [← joint r hi hB]
  let g : A.erase i → J := fun j => j.val
  let pull (w : J → ℝ) := (w i,fun j => w (g j))
  have hs := split (clocks r) i g Subtype.val_injective
    (fun j => (Finset.mem_erase.mp j.property).1)
  have he : win A i ∩ {w | w i ∈ B} = pull ⁻¹' beats (A.erase i) B := by
    ext w
    simp [win,beats,g,pull];aesop
  rw [he,row]
  change Measure.infinitePi (clocks r) (pull ⁻¹' retain B D) = _
  rw [hs.measure_preimage (retain_meas hB hD).nullMeasurableSet,
    hs.measure_preimage (beats_meas hB).nullMeasurableSet]
  exact fresh (fun j => r (g j)) (r i).2 hB hD

/-- Any event with positive row probability eventually occurs, including
the unconditional race in which the death clock beats all competitors. -/
theorem occurs (r : Rate J) {U : Set (J → ℝ)} (hm : MeasurableSet U)
    (hp : row r U ≠ 0) : ∀ᵐ w ∂draws r, ∃ n, w n ∈ U := by
  have hc : row r Uᶜ < 1 := by
    rw [measure_compl hm (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
  refine Eventually.of_forall ?_
  intro n
  let V := Set.pi (↑(Finset.range n) : Set ℕ) (fun _ => Uᶜ)
  have he : draws r V = row r Uᶜ ^ n := by
    unfold draws V
    rw [Measure.infinitePi_pi _ (t:=fun _ : ℕ => Uᶜ) (fun _ _ => hm.compl)]
    simp
  rw [←he]
  refine measure_mono (fun w h i _ hu => h ⟨i,hu⟩)

def every : Finset Channel := {uptake,mend,damage,death,hostile,faithful,changed}

theorem fatal_row (w : Channel → ℝ) (hw : w ∈ win every death) (s : State) :
    w ∈ win (active s) death := by
  intro j _ hj
  exact hw j (by cases j <;> decide) hj

theorem fatal_exists (a : Rates) :
    ∀ᵐ w ∂draws a.rates, ∃ n, ∀ s, w n ∈ win (active s) death := by
  have hd : death ∈ every := by decide
  have hp : row a.rates (win every death) ≠ 0 := by
    rw [winner a.rates hd]
    exact (ENNReal.ofReal_pos.mpr (div_pos a.hδ (total_pos a.rates ⟨death,hd⟩))).ne'
  filter_upwards [occurs a.rates (win_meas every death) hp] with w hw
  obtain ⟨n,hn⟩ := hw
  exact ⟨n,fatal_row _ hn⟩

/-- The state survives n consecutive nonfatal jumps on this clock tape. -/
def survives : ℕ → State → Tape Channel → Prop
  | 0, _, _ => True
  | n+1, s, w => ∃ i ∈ active s, w 0 ∈ win (active s) i ∧
      ∃ s', destination s i = some s' ∧ survives n s' (rest w)

theorem fatal_stops (n : ℕ) (w : Tape Channel)
    (h : ∀ s, w n ∈ win (active s) death) (s : State) : ¬ survives (n+1) s w := by
  induction n generalizing w s with
  | zero =>
    rintro ⟨i,hi,hw,t,ht,_⟩
    have hd : death ∈ active s := by cases s <;> decide
    have hn : i ≠ death := by
      rintro rfl
      cases s <;> simp [destination] at ht
    exact Set.disjoint_left.mp (disjoint (active s) hi hd hn) hw (h s)
  | succ n ih =>
    rintro ⟨i,_,_,t,_,ht⟩
    exact ih (rest w) h t ht

theorem paid_jump (n : ℕ) (s : State) (w : Tape Channel) (h : stream s w n = true) :
    survives (n+1) s w := by
  change bit n s w = true at h
  induction n generalizing s w with
  | zero =>
    rw [bit,emit] at h
    split_ifs at h with hc
    · obtain ⟨i,hi,hw,hm⟩ := hc
      have hf : i = faithful := of_decide_eq_true hm
      subst i
      refine ⟨faithful,hi,hw,intact,?_,trivial⟩
      cases s <;> simp [active,destination] at hi ⊢
  | succ n ih =>
    rw [bit,emit] at h
    split_ifs at h with hc
    · obtain ⟨i,hi,hw,hm⟩ := hc
      cases he : destination s i with
      | none => rw [he] at hm;contradiction
      | some t =>
        rw [he] at hm
        exact ⟨i,hi,hw,t,he,ih t (rest w) hm⟩

theorem stop_later {n m : ℕ} (hn : n ≤ m) (s : State) (w : Tape Channel)
    (h : survives m s w) : survives n s w := by
  induction n generalizing m s w with
  | zero => trivial
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨i,hi,hw,t,ht,hu⟩ := h
      exact ⟨i,hi,hw,t,ht,ih (Nat.le_of_succ_le_succ hn) t (rest w) hu⟩

theorem terminates (a : Rates) :
    ∀ᵐ w ∂draws a.rates, ∃ n, ∀ s, ¬survives (n+1) s w ∧
      ∀ m ≥ n, stream s w m = false := by
  filter_upwards [fatal_exists a] with w hw
  obtain ⟨n,hn⟩ := hw
  refine ⟨n,fun s => ⟨fatal_stops n w hn s,?_⟩⟩
  intro m hm
  cases h : stream s w m with
  | false => rfl
  | true => exact (fatal_stops n w hn s
      (stop_later (Nat.succ_le_succ hm) s w (paid_jump m s w h))).elim

theorem row_regular (r : Rate J) {A : Finset J} (hA : A.Nonempty) :
    ∀ᵐ w ∂row r, ∃ i ∈ A, w ∈ win A i ∧ 0 < w i := by
  have hm : MeasurableSet (⋃ i ∈ A, win A i) :=
    MeasurableSet.biUnion A.countable_toSet (fun i _ => win_meas A i)
  have he : ∀ᵐ w ∂row r, w ∈ ⋃ i ∈ A, win A i := by
    rw [ae_iff]
    change row r (⋃ i ∈ A, win A i)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _),untied r hA,measure_univ,tsub_self]
  have hp : ∀ᵐ w ∂row r, ∀ i : A, 0 < w i.val := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval_infinitePi (clocks r) i.val).quasiMeasurePreserving.ae
      (positive_clock (r i.val).2)
  filter_upwards [he,hp] with w hw hw'
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hw
  exact ⟨i,hi,hu,hw' ⟨i,hi⟩⟩

theorem regular (a : Rates) :
    ∀ᵐ w ∂draws a.rates, ∀ n s, ∃ i ∈ active s, w n ∈ win (active s) i ∧ 0 < w n i := by
  rw [ae_all_iff]
  intro n
  suffices hh : ∀ᵐ w ∂row a.rates, ∀ s, ∃ i ∈ active s, w ∈ win (active s) i ∧ 0 < w i from
    (measurePreserving_eval_infinitePi (fun _ : ℕ => row a.rates) n).quasiMeasurePreserving.ae hh
  filter_upwards [row_regular a.rates (active_nonempty intact),
    row_regular a.rates (active_nonempty charged),row_regular a.rates (active_nonempty damaged),
    row_regular a.rates (active_nonempty damagedCharged)] with w h₁ h₂ h₃ h₄
  intro s
  cases s <;> assumption

end RenewableSelfRevision.Parent
