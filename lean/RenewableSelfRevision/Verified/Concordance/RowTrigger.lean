import RenewableSelfRevision.HistoricalGradientAudit.Suspicion

/- The unconditional probability in the worked example following Corollary 20.11. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {Ω : Type*} {S : ℕ → Set Ω}

private theorem signSum (h : Antitone S) (ω : Ω) (n : ℕ) :
    (∑ i ∈ range n, signTest S i ω) + (S 0).indicator (fun _ => (1:ℝ)) ω =
    (∑ i ∈ range n, (S (i+1)).indicator (fun _ => (1:ℝ)) ω) +
      (S n).indicator (fun _ => (1:ℝ)) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    by_cases hm : ω ∈ S (n+1)
    · have h' := h (Nat.le_succ n) hm
      rw [signValue S n hm,indicator_of_mem hm,indicator_of_mem h' (fun _ => (1:ℝ))] at *
      linarith
    have hh : signTest S n ω = -(S n).indicator (fun _ => (1:ℝ)) ω := by
      by_cases hw : ω ∈ S n
      · have hb : ω ∈ firstExit S n := ⟨hw,hm⟩
        simp [signTest,hm,hb,hw]
      · have hb : ω ∉ firstExit S n := fun hu => hw hu.1
        simp [signTest,hm,hb,hw]
    rw [hh,indicator_of_notMem hm]
    linarith

theorem flag98 (h : Antitone S) (h0 : S 0 = univ) :
    {ω | 3/4 < |oldEstimate S 128 ω|} = S 98 := by
  ext ω
  let a := fun i : ℕ => (S (i+1)).indicator (fun _ => (1:ℝ)) ω
  have H := signSum h ω 128
  rw [h0,indicator_of_mem (mem_univ _)] at H
  change (∑ i ∈ range 128, signTest S i ω) + 1 =
    (∑ i ∈ range 128, a i) + a 127 at H
  have ha (i : ℕ) : 0 ≤ a i := indicator_nonneg (fun _ _ => zero_le_one) _
  change 3/4 < |oldEstimate S 128 ω| ↔ ω ∈ S 98
  unfold oldEstimate
  push_cast
  constructor
  · intro hn
    by_contra hb
    have hz (i : ℕ) (hi : 97 ≤ i) : a i = 0 :=
      indicator_of_notMem (fun hw => hb (h (show 98 ≤ i+1 by omega) hw)) _
    have hl : (∑ i ∈ range 128, a i) ≤ 97 := by
      have hh : (∑ i ∈ range 128, a i) = ∑ i ∈ range 97, a i := by
        symm
        exact sum_subset (range_mono (by decide)) fun i _ hi =>
          hz i (le_of_not_gt (fun he => hi (mem_range.mpr he)))
      rw [hh]
      calc
        _ ≤ ∑ _i ∈ range 97, (1:ℝ) := sum_le_sum fun i _ => by
          unfold a; by_cases hi : ω ∈ S (i+1) <;> simp [hi]
        _ = 97 := by simp
    rw [hz 127 (by decide)] at H
    exact (not_lt.mpr (abs_le.mpr ⟨by linarith [sum_nonneg (s:=range 128) (fun i _ => ha i)],
      by linarith⟩)) hn
  · intro hm
    have hl : 98 ≤ ∑ i ∈ range 128, a i := by
      calc
        (98:ℝ) = ∑ _i ∈ range 98, (1:ℝ) := by simp
        _ = ∑ i ∈ range 98, a i := sum_congr rfl fun i hi =>
          (indicator_of_mem (h (mem_range.mp hi) hm) (fun _ => (1:ℝ))).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by decide)) fun i _ _ => ha i
    exact lt_of_lt_of_le (by linarith [ha 127]) (le_abs_self _)

theorem exactFlagProbability :
    ∃ (S : ℕ → Set ℝ) (F : Filtration ℕ (inferInstance : MeasurableSpace ℝ)),
      Centered uniformUnit F 128 1 (signTest S) ∧
      uniformUnit.real {ω | 3/4 < |oldEstimate S 128 ω|} = (1/2:ℝ)^98 ∧
      uniformUnit[{ω | 3/4 < |oldEstimate S 128 ω|} | {ω | signTest S 127 ω = 1}] = 1 := by
  obtain ⟨_,S,hh,_,hl,_⟩ := positiveAllowance (r:=1/2) (by norm_num)
  have hc : Centered uniformUnit _ 128 1 (signTest S) :=
    fair hh.start hh.observed hh.nested (by intro i; rw [hl,hl,pow_succ]; ring)
  refine ⟨S,_,hc,?_,?_⟩
  · rw [flag98 hh.nested hh.start,hl]
  have hp : uniformUnit (S 128) ≠ 0 := by
    intro he
    have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he
    rw [hl] at hz
    exact (by positivity : 0 < (1/2:ℝ)^128).ne' hz
  rw [← observedTrigger S 127,cond_apply (hh.observed _),inter_eq_self_of_subset_left
    (trigger hh.nested (n:=128) (by norm_num)),ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

end RenewableSelfRevision.HistoricalGradientAudit
