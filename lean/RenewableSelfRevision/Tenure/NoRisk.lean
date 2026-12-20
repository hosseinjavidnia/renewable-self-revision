import RenewableSelfRevision.Tenure.Preserve

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Perron Transport Sensitivity Markov Finset
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A]
  [Fintype V] (M : Block S A) (R : Routes M.eigen.law V) (o : S)

/-- No depletion circuit. A sufficiently large fixed paid preparation suffices. -/
theorem finite_buffer (hp : Formation p κ γ) (h : R.Cut)
    (hw : ∀ l, ¬positiveCircuit (R.lifted o) (Law.net (R.lists o l))) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ n : ℕ, l ≤ mix p (normalized M R o) n ∧
      mix p (normalized M R o) n ≤ u := by
  obtain ⟨B,hB,hB'⟩ := (hp.pos.and
    (tendsto_natCast_atTop_atTop.eventually (bounded_identity M R o h hw))).exists
  obtain ⟨u,hu,he⟩ := hp.ceiling (service M R o)
  have hc := zero_lt_one.trans_le M.distortion_ge
  refine ⟨p B*M.distortion⁻¹,u,by positivity,hu,fun n => ⟨?_,he n⟩⟩
  apply le_trans _ (hp.one_size (service M R o) n B)
  apply mul_le_mul_of_nonneg_left _ hB.le
  rw [normalized,hB',le_div_iff₀ (pow_pos M.eigen.pos n)]
  have he' := M.shadow_lower o n (histories A n) (fun w => (mem_histories n w).mp)
  rw [M.eigen.law.totalPath,mul_one] at he'
  exact he'

theorem no_delay (hp : Formation p κ γ) (h : R.Cut)
    (hw : ∀ l, ¬positiveCircuit (R.lifted o) (Law.net (R.lists o l))) :
    Tendsto (fun n : ℕ => -log (mix p (normalized M R o) n)/log n) atTop (𝓝 0) := by
  obtain ⟨l,u,hl,hu,he⟩ := finite_buffer M R o hp h hw
  have ht := log_offset (x:=fun _ => 1) (y:=mix p (normalized M R o))
    (Eventually.of_forall fun _ => one_pos) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    hl hu (Eventually.of_forall fun n => by simpa using he n)
  simpa only [log_one,sub_zero,Function.comp_apply,neg_zero,neg_div] using ht.neg

end RenewableSelfRevision.Tenure
