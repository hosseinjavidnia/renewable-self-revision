import RenewableSelfRevision.EntranceAudit.Again
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Window
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d : ℝ} {τ : Ω → ℝ≥0∞} {A : Set Ω} {𝓕 : Window Ω}

def Readable (d : ℝ) (A : Set Ω) :=
  ∃ M : Set (Icc 0 d → Y), MeasurableSet M ∧
    ∀ w, w ∈ A ↔ (fun t => P.Z w t.val) ∈ M

def observe (τ : Ω → ℝ≥0∞) (A : Set Ω) :=
  {w | τ w ≠ ⊤ ∧ P.next w (τ w).toReal ∈ A}

omit [PolishSpace Y] [BorelSpace Y] in
theorem Readable.measurable {P : Process Y Ω} (h : P.Readable d A) : MeasurableSet A := by
  obtain ⟨M,hm,he⟩ := h
  have hh : Measurable (fun w => fun t : Icc 0 d => P.Z w t.val) :=
    measurable_pi_lambda _ fun t => P.state _ t.property.1
  exact (hm.preimage hh).congr (Set.ext fun w => (he w).symm)

theorem window_records {J : Type*} {V : J → ℝ → Y} {F : Window J} {σ : J → ℝ≥0∞}
    (hV : F.Adapted V) (hs : F.Down σ) {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    Measurable[F.F t] (fun w u => read (encode (V w) t,(clip σ t w).toReal+
      (u : Icc 0 d).val)) := by
  letI := F.F t
  exact measurable_pi_lambda _ (fun u => decoded.comp (Measurable.prodMk
      (saved (Z:=V) ht (fun s he => (hV s he.1).mono (F.inc he.2) le_rfl)
        (D:=fun _ => 0) measurable_const).fst
      ((hs.clip_seen ht).ennreal_toReal.add measurable_const)))

theorem read_after {P : Process Y Ω} {x : Y} (h : P.Readable d A) (hs : (P.view x).Down τ) :
    (P.view x).Known (plus τ d) (P.observe τ A) := by
  obtain ⟨M,hm,he⟩ := h
  intro t ht
  let f (w : Ω) (u : Icc 0 d) := read (encode (P.Z w) t,(clip τ t w).toReal+u.val)
  have hh : Measurable[(P.view x).F t] f :=
    window_records (P.adapted x) hs ht d
  refine (((hs.plus_time d) t ht).inter (hm.preimage hh)).congr ?_
  ext w
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,observe]
  refine and_congr_right (fun hw => ?_)
  have ha : τ w ≤ ENNReal.ofReal t := le_self_add.trans hw
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have eq : f w = fun u : Icc 0 d => P.Z (P.next w (τ w).toReal) u.val := by
    ext u
    have hu := u.property
    have hl := ENNReal.toReal_nonneg (a:=τ w)
    have hq : (τ w).toReal + u.val ≤ t := by
      rw [←ENNReal.ofReal_le_ofReal_iff ht,ENNReal.ofReal_add hl hu.1,ENNReal.ofReal_toReal hn]
      exact (add_le_add_left (ENNReal.ofReal_le_ofReal hu.2) (τ w)).trans hw
    rw [P.shift _ _ _ hl hu.1]
    unfold f clip
    rw [if_pos ha]
    exact right ⟨add_nonneg hl hu.1,hq⟩ (P.cad w _ (add_nonneg hl hu.1))
  rw [eq,he,and_iff_right hn]

theorem all_down (hc : IsClosed U) (x : Y) (d : ℝ) (n : ℕ) :
    (P.view x).Down (sequence P.Z U d n) := by
  induction n with
  | zero => exact Window.closed hc (P.adapted x) P.cad
  | succ n ih => exact again_down hc (P.adapted x) P.cad (ih.plus_time _)

omit [PolishSpace Y] [BorelSpace Y] in
theorem all_reached (hc : IsClosed U) {w : Ω} {n : ℕ} (h : sequence P.Z U d n w ≠ ⊤) :
    P.Z w (sequence P.Z U d n w).toReal ∈ U := by
  cases n with
  | zero => exact reached hc (P.cad w) h
  | succ n => exact (reached_again hc P.cad h).1

omit [PolishSpace Y] [BorelSpace Y] in
theorem ordered (hc : IsClosed U) (n : ℕ) :
    plus (sequence P.Z U d n) (2*d) ≤ sequence P.Z U d (n+1) := by
  intro w
  by_cases h : sequence P.Z U d (n+1) w = ⊤
  · rw [h];exact le_top
  exact (reached_again hc P.cad h).2
end Process
end RenewableSelfRevision.EntranceAudit
