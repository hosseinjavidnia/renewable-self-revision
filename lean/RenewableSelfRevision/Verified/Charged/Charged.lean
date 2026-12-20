import RenewableSelfRevision.Verified.Parent.ParentLifetime

noncomputable section
namespace RenewableSelfRevision.Parent.Charged
open HistoricalBasal HistoricalBasal.Repaired HistoricalBasal.Repaired.State Channel
open MeasureTheory Filter Topology
open scoped ENNReal Classical

def delta (a : Rates) := a.d+(a.δ+a.ρ)
theorem pos (a : Rates) : 0 < delta a := add_pos a.hd (add_pos a.hδ a.hρ)

def actual (a : Rates) := Repaired.total a.q a.u a.r a.d (a.δ+a.ρ) a.b

theorem repaired_limit (a : Rates) (s : State) :
    (∫⁻ w, offspring (stream s w) ∂draws a.rates) = ENNReal.ofReal (actual a s) := by
  have hl := add_pos a.hδ a.hρ
  refine (lintegral_map (show Measurable offspring from Measurable.iSup count_meas)
    (stream_meas s)).symm.trans ?_
  change (∫⁻ w, offspring w ∂parent a s) = _
  unfold offspring
  rw [lintegral_iSup count_meas count_mono]
  simp_rw [finite_expectation a.hu a.hr a.hd.le hl a.hq a.hq'.le a.hb (race a)]
  have hm := (iterate a.hu a.hr a.hd.le hl a.hq a.hb).1
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    (converges a.hu a.hr a.hd.le hl a.hq a.hb s)
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup (fun _ _ hle => ENNReal.ofReal_mono (hm hle s))) ht

theorem repaired_equations (a : Rates) :
    let l := a.δ+a.ρ
    let x := actual a intact
    let y := actual a charged
    let R := a.r/(a.r+l)
    x = factor a.u a.r a.d l * y ∧
    (a.b+a.d+l)*y = a.b*(a.q+x)+a.d*R*x ∧
    actual a damaged = a.u/(a.u+l)*(R*x) ∧ actual a damagedCharged = R*x ∧
    x = value a.q a.u a.r a.d l a.b := by
  have hl := add_pos a.hδ a.hρ
  have h := equation a.hu a.hr a.hd.le hl a.hq a.hb
  obtain ⟨h₁,h₂,h₃⟩ := formula a.hu a.hr a.hd.le hl a.hb h
  have h₄ := congrFun h damaged
  have h₅ := congrFun h damagedCharged
  simp only [step] at h₄ h₅
  rw [h₅] at h₄
  exact ⟨h₁,h₂,h₄,h₅,h₃⟩

/-- Conservative reward uses the original clocks. Stop at damage, death or hostile entry. -/
def pay (v : State → History → ℝ≥0∞) (i : Channel) (w : History) : ℝ≥0∞ :=
  match i with
  | uptake => v charged w
  | faithful => 1 + v intact w
  | changed => v intact w
  | _ => 0

def permitted : State → Finset Channel
  | intact => active intact
  | charged => active charged
  | _ => ∅

def stopped : ℕ → State → History → ℝ≥0∞
  | 0, _, _ => 0
  | n+1,s,w => ∑ i ∈ permitted s, if w 0 ∈ win (permitted s) i then pay (stopped n) i (rest w) else 0

theorem measured (n : ℕ) (s : State) : Measurable (stopped n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite ((measurable_pi_apply 0) (win_meas (permitted s) i)) _ measurable_const
    cases i <;> first | exact measurable_const | exact (ih _).comp rest_meas |
      exact measurable_const.add ((ih _).comp rest_meas)

theorem grows : Monotone stopped := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ _ => bot_le
  | succ n ih =>
    intro s w
    simp only [stopped]
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · cases i <;> first | exact le_rfl | exact ih _ _ | exact add_le_add le_rfl (ih _ _)
    · exact le_rfl

theorem step_count (a : Rates) (s : State) (hs : s=intact ∨ s=charged) (n : ℕ) :
    (∫⁻ w, stopped (n+1) s w ∂draws a.rates) =
    ∑ i ∈ active s, ENNReal.ofReal ((a.rates i).1 / total a.rates (active s)) *
      ∫⁻ w, pay (stopped n) i w ∂draws a.rates := by
  refine decompose a.rates (active_nonempty s) (measured _ _) (pay (stopped n)) ?_
  intro i hi w hw
  have he : permitted s = active s := by rcases hs with rfl|rfl <;> rfl
  rw [stopped,he,Finset.sum_eq_single_of_mem i hi]
  · exact if_pos hw
  · intro j hj hji
    exact if_neg (fun hx => Set.disjoint_left.mp (disjoint (active s) hj hi hji) hx hw)

def trunc (a : Rates) := limited a.q a.u a.r 0 (delta a) a.b
def conservative (a : Rates) := Repaired.total a.q a.u a.r 0 (delta a) a.b

theorem finite_stopped (a : Rates) (n : ℕ) (s : State) (hs : s=intact ∨ s=charged) :
    (∫⁻ w, stopped n s w ∂draws a.rates) = ENNReal.ofReal (trunc a n s) := by
  induction n generalizing s with
  | zero => simp [stopped,trunc,limited]
  | succ n ih =>
    have hu := a.hu
    have hb := a.hb
    have hq := a.hq
    have hq' := sub_pos.mpr a.hq'
    have hl := pos a
    have nn (t : State) : 0 ≤ trunc a n t :=
      (iterate a.hu a.hr (le_refl 0) hl a.hq a.hb).1 (Nat.zero_le n) t
    have hx := nn intact
    have hy := nn charged
    have hp : (∫⁻ w, 1 + stopped n intact w ∂draws a.rates) =
        1 + ENNReal.ofReal (trunc a n intact) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        ih intact (.inl rfl)]
    rw [step_count a s hs]
    rcases hs with rfl|rfl
    · rw [(totals a).1,add_assoc]
      simp [active,Rates.rates,pay,ih charged (.inr rfl)]
      change ENNReal.ofReal (a.u/(a.u+delta a))*ENNReal.ofReal (trunc a n charged) =
        ENNReal.ofReal (Repaired.step a.q a.u a.r 0 (delta a) a.b (trunc a n) intact)
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp [Repaired.step,div_mul_eq_mul_div]
    · rw [(totals a).2.1,add_assoc]
      simp [active,Rates.rates,pay,hp,ih intact (.inl rfl)]
      change ENNReal.ofReal (a.b*a.q/(a.b+delta a))*(1+ENNReal.ofReal (trunc a n intact)) +
        ENNReal.ofReal (a.b*(1-a.q)/(a.b+delta a))*ENNReal.ofReal (trunc a n intact) =
        ENNReal.ofReal (Repaired.step a.q a.u a.r 0 (delta a) a.b (trunc a n) charged)
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hx,
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      simp only [Repaired.step]
      ring

def stopped_count (s : State) (w : History) := ⨆ n, stopped n s w

theorem stopped_limit (a : Rates) (s : State) (hs : s=intact ∨ s=charged) :
    (∫⁻ w, stopped_count s w ∂draws a.rates) = ENNReal.ofReal (conservative a s) := by
  unfold stopped_count
  rw [lintegral_iSup (fun n => measured n s) (fun _ _ h => grows h s)]
  simp_rw [finite_stopped a _ s hs]
  have hm := (iterate a.hu a.hr (le_refl 0) (pos a) a.hq a.hb).1
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    (converges a.hu a.hr (le_refl 0) (pos a) a.hq a.hb s)
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup (fun _ _ hle => ENNReal.ofReal_mono (hm hle s))) ht

theorem two_starts (a : Rates) :
    (∫⁻ w, stopped_count intact w ∂draws a.rates) =
      ENNReal.ofReal (Hereditary.mean a.q a.u a.b (delta a)) ∧
    (∫⁻ w, stopped_count charged w ∂draws a.rates) =
      ENNReal.ofReal (Hereditary.start a.q a.u a.b (delta a)) := by
  have h := equation a.hu a.hr (le_refl 0) (pos a) a.hq a.hb
  have hx : conservative a intact = a.u/(a.u+delta a)*conservative a charged := by
    simpa [Repaired.step,conservative,div_mul_eq_mul_div] using congrFun h intact
  have hy : conservative a charged = a.b/(a.b+delta a)*(a.q+conservative a intact) := by
    simpa [Repaired.step,conservative,div_mul_eq_mul_div] using congrFun h charged
  obtain ⟨he,hc⟩ := Hereditary.moments a.hu a.hb (pos a) hx hy
  rw [stopped_limit a intact (.inl rfl),stopped_limit a charged (.inr rfl),he,hc]
  exact ⟨rfl,rfl⟩

theorem charged_mean (a : Rates) :
    let l := a.δ+a.ρ
    let A := factor a.u a.r a.d l
    let R := a.r/(a.r+l)
    (∫⁻ w, offspring (stream charged w) ∂draws a.rates) =
      ENNReal.ofReal (a.b*a.q/(a.d+l-A*a.d*R+(1-A)*a.b)) := by
  obtain ⟨h₁,h₂,_⟩ := repaired_equations a
  obtain ⟨_,ha,hi⟩ := Repaired.rates a.hu a.hr a.hd.le (add_pos a.hδ a.hρ)
  have hp := add_pos hi (mul_pos (sub_pos.mpr ha.2) a.hb)
  dsimp only
  rw [repaired_limit]
  congr 1
  rw [eq_div_iff hp.ne']
  rw [h₁] at h₂
  linear_combination h₂

/-- Deleting all jumps after the first damage cannot add a faithful daughter. -/
theorem subset_finite (n : ℕ) (s : State) (w : History) :
    stopped n s w ≤ count n (stream s w) := by
  induction n generalizing s w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stopped]
    by_cases h : ∃ i ∈ permitted s, w 0 ∈ win (permitted s) i
    · obtain ⟨i,hi,hw⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [if_pos hw]
        have he : permitted s = active s := by cases s <;> simp [permitted] at hi ⊢
        have hd : s = intact ∨ s = charged := by
          cases s <;> simp [permitted] at hi ⊢
        rw [he] at hi hw
        rw [stream_eq s i hi w hw]
        rcases hd with rfl|rfl
        · cases i <;> first | exact bot_le | exact (ih charged (rest w)).trans_eq (zero_add _).symm |
            simp [active] at hi
        · cases i <;> first | exact bot_le | exact (ih intact (rest w)).trans_eq (zero_add _).symm |
            exact add_le_add le_rfl (ih intact (rest w)) | simp [active] at hi
      · intro j hj hji
        exact if_neg (fun hx => Set.disjoint_left.mp (disjoint (permitted s) hj hi hji) hx hw)
    · rw [Finset.sum_eq_zero (fun i hi => if_neg (fun hx => h ⟨i,hi,hx⟩))]
      exact bot_le

theorem subset (s : State) (w : History) :
    stopped_count s w ≤ offspring (stream s w) :=
  iSup_le (fun n => (subset_finite n s w).trans (le_iSup (fun k => count k (stream s w)) n))

end RenewableSelfRevision.Parent.Charged
