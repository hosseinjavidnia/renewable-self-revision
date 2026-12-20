import RenewableSelfRevision.Reversal.Check

noncomputable section
namespace RenewableSelfRevision.Reversal.Opposed
open Real Finset Filter Topology Perron Perron.Block Markov Markov.Law Sensitivity Transport
open scoped Classical
variable {r θ a : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : 0 < θ)

def balanced (a : ℝ) : Calibrated (P hr a) (P hr a) θ (work θ a) where
  toMatch := (reciprocal hr a).toMatch
  positive := ht
  potential := (reciprocal hr a).φ
  ratio i x hx := by
    have hh := (reciprocal hr a).ratio i x hx
    dsimp only [work]
    rw [mul_assoc,mul_div_cancel_left₀ _ ht.ne']
    exact hh

include ht in
theorem hidden_entropy (ha : a ≠ 0) :
    0 < (balanced hr ht a).toMatch.KL () ∧
    log ((∑ x, (P hr a).p () x)/(∑ x, (P hr a).p () (!x))) = 0 := by
  have he := (balanced hr ht a).feed ()
  rw [div_self (P hr a).eigen.pos.ne',log_one,zero_add] at he
  have hh : (P hr a).localMean (work θ a) () = θ*a*tanh (a/2) := (measured hr a).1
  have hv : 0 < θ*a*tanh (a/2) := by
    rw [tanh_eq_sinh_div_cosh]
    rcases ha.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht h)
        (div_neg_of_neg_of_pos (sinh_neg_iff.mpr (by linarith)) (cosh_pos _))
    exact mul_pos (mul_pos ht h) (div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _))
  have hs : ∑ x, (P hr a).p () x = r := by linarith [(failure hr a).1]
  refine ⟨pos_of_mul_pos_right (hv.trans_eq (hh.symm.trans he)) ht.le,?_⟩
  have hu : ∑ x, (P hr a).p () (!x) = r := by simpa [Fintype.sum_bool,add_comm] using hs
  rw [hs,hu,div_self hr.1.ne',log_one]

include ht in
theorem small :
    Tendsto (fun a => limUnder atTop (fun B => B^2*
      log (r / factor (survival (P hr a) (R hr θ a) () B))/(θ*minimum θ a)))
      (𝓝[≠] 0) (𝓝 (π^2/4)) := by
  have hv : 0 < variance (P hr) flag () 0 := by simp [spread]
  have hh := ((forcing hr ht).double_limit () (R hr θ) hv (by
    filter_upwards with a
    have he : feed (P hr) (work θ) () a = minimum θ a := (measured hr a).1
    rw [he]
    exact ⟨label _ _ _ _,isolated _ _ _ _⟩)).2
  have he (a : ℝ) : feed (P hr) (work θ) () a = minimum θ a := (measured hr a).1
  simpa only [loss,he,root] using hh

end RenewableSelfRevision.Reversal.Opposed
