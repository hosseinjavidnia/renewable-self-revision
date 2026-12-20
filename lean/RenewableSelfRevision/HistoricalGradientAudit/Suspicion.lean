import RenewableSelfRevision.HistoricalGradientAudit.Survivors

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ} {β : ℝ}

def signTest (S : ℕ → Set Ω) (i : ℕ) :=
  (S (i+1)).indicator (fun _ => (1:ℝ)) - (firstExit S i).indicator (fun _ => (1:ℝ))

theorem signValue (S : ℕ → Set Ω) (i : ℕ) {ω : Ω} (hw : ω ∈ S (i+1)) :
    signTest S i ω = 1 := by simp [signTest,Set.indicator,firstExit,hw]

theorem fair {n : ℕ} (h0 : S 0 = univ) (hm : ∀ i, MeasurableSet (S i))
    (hh : Antitone S) (hp : ∀ i, μ.real (S (i+1)) = μ.real (S i)/2) :
    Centered μ (blindPast m S hh) n 1 (signTest S) := by
  let F := blindPast m S hh
  have he : History F S := asHistory m h0 hm hh
  constructor
  · intro i _
    exact (measurable_const.indicator (he.past _)).sub
      (measurable_const.indicator ((F.mono (Nat.le_succ i) _ (he.past i)).diff (he.past _)))
  · intro i _ ω
    by_cases hw : ω ∈ S (i+1)
    · rw [signValue _ _ hw,abs_one]
    by_cases hr : ω ∈ firstExit S i <;> simp [signTest,Set.indicator,hw,hr]
  intro i _
  have hx := he.exits i
  have hz : (fun _ => (0:ℝ)) =ᵐ[μ] μ[signTest S i|F i] := by
    have hu := (integrable_const (μ:=μ) (1:ℝ)).indicator (hm (i+1))
    have hv := (integrable_const (μ:=μ) (1:ℝ)).indicator hx
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le i) (hu.sub hv)
      (fun _ _ _ => (integrable_const _).integrableOn) _ stronglyMeasurable_const.aestronglyMeasurable
    intro A hA _
    simp only [Pi.sub_apply]
    rw [setIntegral_const,smul_zero,integral_sub hu.integrableOn hv.integrableOn,
      setIntegral_indicator (hm _),setIntegral_indicator hx,setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    rcases hA.2 with h|h
    · have hsub : firstExit S i ⊆ A := fun _ h' => h h'.1
      rw [inter_eq_self_of_subset_right ((hh (Nat.le_succ i)).trans h),
        inter_eq_self_of_subset_right hsub,firstExit,measureReal_diff (hh (Nat.le_succ i)) (hm _),hp]
      ring
    have h1 : A ∩ S (i+1) = ∅ := by
      ext ω; exact iff_of_false (fun hw => h (hh (Nat.le_succ _) hw.2) hw.1) (by simp)
    have h2 : A ∩ firstExit S i = ∅ := by
      ext ω; exact iff_of_false (fun hw => h hw.2.1 hw.1) (by simp)
    rw [h1,h2]
    simp
  exact hz.symm

def oldEstimate (S : ℕ → Set Ω) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ range n, signTest S i ω)/n

theorem trigger (hh : Antitone S) {n : ℕ} (hn : 0 < (n:ℝ)) :
    S n ⊆ {ω | 3/4 < |oldEstimate S n ω|} := by
  intro ω hω
  have he : (∑ i ∈ range n, signTest S i ω) = (n:ℝ) := by
    calc
      _ = ∑ _i ∈ range n, (1:ℝ) :=
        sum_congr rfl fun i hi => signValue S i (hh (mem_range.mp hi) hω)
      _ = _ := by simp
  simp only [mem_setOf_eq,oldEstimate,he,div_self hn.ne']
  norm_num

theorem nominal (h : Centered μ F 128 1 (signTest S)) :
    2*HistoricalFormation.radius (1/4) 1 128 < 3/4 ∧
    μ.real {ω | 3/4 < |oldEstimate S 128 ω|} ≤ 1/4 := by
  have hr : HistoricalFormation.radius (1/4) 1 128 < 3/8 := by
    unfold HistoricalFormation.radius
    rw [sqrt_lt' (by norm_num : (0:ℝ) < 3/8)]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  refine ⟨by linarith,?_⟩
  have hh := measured (t:=fun _ : Unit => (0:ℝ)) (est:=fun _ => oldEstimate S 128)
    (hits:=fun _ => signTest S) (β:=fun _ _ _ => 0) (b:=0)
    (by norm_num : 0 < ((128:ℕ):ℝ)) (by norm_num : (1/4:ℝ) ∈ Set.Ioc 0 1) zero_le_one
    (fun _ => h) (by simp) (by simp [oldEstimate])
  norm_num at hh
  refine le_trans (measureReal_mono ?_) hh
  intro ω hω
  exact lt_trans (show HistoricalFormation.radius (1/4) 1 128 < 3/4 by linarith) hω

theorem observedTrigger (S : ℕ → Set Ω) (i : ℕ) :
    S (i+1) = {ω | signTest S i ω = 1} := by
  ext ω
  constructor
  · exact signValue _ _
  intro h
  by_contra hb
  by_cases hw : ω ∈ firstExit S i <;> norm_num [signTest,Set.indicator,hb,hw] at h

theorem exactRepeat (F : Filtration ℕ m) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Centered μ F 128 1 (fun _ _ => 0) := by
  constructor
  · exact fun _ _ => measurable_const
  · simp
  intro i _
  exact Filter.EventuallyEq.of_eq condExp_zero

theorem conditionalFailure :
    ∃ (S : ℕ → Set ℝ) (F : Filtration ℕ (inferInstance : MeasurableSpace ℝ)),
      MeasurableSet (S 128) ∧ uniformUnit.real (S 128) = (1/2:ℝ)^128 ∧
      Centered uniformUnit F 128 1 (signTest S) ∧
      uniformUnit.real {ω | 3/4 < |oldEstimate S 128 ω|} ≤ 1/4 ∧
      uniformUnit[{ω | 3/4 < |oldEstimate S 128 ω|} | S 128] = 1 := by
  obtain ⟨_,S,hh,_,hl,_⟩ := positiveAllowance (r:=1/2) (by norm_num)
  have hc : Centered uniformUnit _ 128 1 (signTest S) :=
    fair hh.start hh.observed hh.nested (by intro i; rw [hl,hl,pow_succ]; ring)
  refine ⟨S,_,hh.observed _,hl _,hc,(nominal hc).2,?_⟩
  have hp : uniformUnit (S 128) ≠ 0 := by
    intro he
    have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he
    rw [hl] at hz
    exact (by positivity : 0 < (1/2:ℝ)^128).ne' hz
  rw [cond_apply (hh.observed _),inter_eq_self_of_subset_left
    (trigger hh.nested (n:=128) (by norm_num)),ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

end RenewableSelfRevision.HistoricalGradientAudit
