import RenewableSelfRevision.Forcing.Odd

noncomputable section
namespace RenewableSelfRevision.Forcing.Odd
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

def force (s d : ℝ) := s*(1+d)/(1-d)
def high (s d : ℝ) := (exp (force s d)-1)/(exp (force s d)-d)
def low (s d : ℝ) := d*high s d
def noise (s d : ℝ) :=
  4*(force s d)^2 * low s d * high s d * (2-low s d-high s d)/(low s d+high s d)^3

variable {s d K : ℝ} (hs : 0 < s) (hd : d ∈ Set.Ioo (0:ℝ) 1)

include hs hd in
theorem pos : 0 < force s d := div_pos (mul_pos hs (add_pos one_pos hd.1)) (sub_pos.mpr hd.2)

include hs hd in
theorem upper : high s d ∈ Set.Ioo (0:ℝ) 1 := by
  have he := one_lt_exp_iff.mpr (pos hs hd)
  have hp := sub_pos.mpr (hd.2.trans he)
  exact ⟨div_pos (sub_pos.mpr he) hp,(div_lt_one hp).mpr (by linarith [hd.2])⟩

def rates : Rates where
  u := low s d
  v := high s d
  hu := ⟨mul_pos hd.1 (upper hs hd).1,
    (mul_lt_of_lt_one_left (upper hs hd).1 hd.2).trans (upper hs hd).2⟩
  hv := upper hs hd

include hs hd in
theorem ratio : log ((1-low s d)/(1-high s d)) = force s d := by
  have he := one_lt_exp_iff.mpr (pos hs hd)
  have hp := sub_pos.mpr (hd.2.trans he)
  suffices (1-low s d)/(1-high s d) = exp (force s d) by rw [this,log_exp]
  rw [div_eq_iff (sub_pos.mpr (upper hs hd).2).ne',low,high]
  field_simp
  ring

include hs hd in
theorem prescribed : (rates hs hd).block.localMean (Rates.bill (force s d)) true = s := by
  rw [Rates.center]
  have hv := (upper hs hd).1
  have ht := sub_pos.mpr hd.2
  have hp : 0 < low s d + high s d := add_pos (rates hs hd).hu.1 hv
  change force s d * (high s d - low s d) / (low s d + high s d) = s
  rw [div_eq_iff hp.ne',low]
  unfold force
  field_simp
  ring

include hs hd in
theorem noisy : 0 < noise s d := by
  have hz : 0 < 2 - low s d - high s d := by
    have hu : low s d < 1 := (rates hs hd).hu.2
    linarith [hu,(upper hs hd).2]
  have hu : 0 < low s d := (rates hs hd).hu.1
  have hv := (upper hs hd).1
  have hp := pos hs hd
  unfold noise
  positivity

include hs in
theorem small : Tendsto (noise s) (𝓝[>] 0) (𝓝 0) := by
  have hf : ContinuousAt (force s) 0 := by unfold force;fun_prop (disch:=norm_num)
  have hv : ContinuousAt (high s) 0 := by
    unfold high
    exact (hf.rexp.sub continuousAt_const).div (hf.rexp.sub continuousAt_id)
      (by simp)
  have hu : ContinuousAt (low s) 0 := continuousAt_id.mul hv
  have hp : 0 < low s 0 + high s 0 := by
    simp only [low,high,force,add_zero,sub_zero,mul_one,div_one,zero_mul,zero_add]
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hs)) (exp_pos s)
  have hn : ContinuousAt (noise s) 0 := by
    unfold noise
    exact ((((continuousAt_const.mul (hf.pow 2)).mul hu).mul hv).mul
      ((continuousAt_const.sub hu).sub hv)).div ((hu.add hv).pow 3) (pow_pos hp 3).ne'
  have he := hn.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  rw [show noise s 0 = 0 by simp [noise,low]] at he
  exact he

/-- Reversal interchanges the two physical labels. After relabeling, the
reverse protocol is the same rule with the states interchanged. Positive
critical loss can approach zero at any fixed positive thermal mean. -/
theorem obstruction (hs' : 0 < s) (hK : 0 < K) :
    ∃ (P : Rates) (a L : ℝ), 0 < a ∧
      (∀ i x, P.reversed.block.p i x = P.block.p (!i) (!x)) ∧
      Nonempty (Calibrated P.block P.reversed.block 1 (Rates.bill a)) ∧
      P.block.localMean (Rates.bill a) true = s ∧ 0 < L ∧ L < K ∧
      Tendsto (fun B => loss P.block (store P.block (Rates.bill a) s) true B / s)
        atTop (𝓝 L) := by
  have he : Tendsto (fun d => π^2 * noise s d / 8 / s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((small hs').const_mul (π^2)).div_const 8).div_const s
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have htiny : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
    (eventually_lt_nhds (one_pos : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd',hd'',hk⟩ := (hpos.and (htiny.and (he.eventually (gt_mem_nhds hK)))).exists
  have h : d ∈ Set.Ioo (0:ℝ) 1 := ⟨hd',hd''⟩
  let P := rates hs' h
  have hv : covariance (Rates.bill (force s d)) (Rates.bill (force s d)) true
      P.block.eigen.law = noise s d := P.variance _
  have hn := noisy hs' h
  have hm : P.block.localMean (Rates.bill (force s d)) true = s := prescribed hs' h
  have ht := (port_limit _ true _ (hn.trans_eq hv.symm)).div_const s
  rw [hm,hv] at ht
  exact ⟨P,_,_,pos hs' h,P.parity,⟨P.calibration (ratio hs' h)⟩,hm,
    div_pos (div_pos (mul_pos (pow_pos pi_pos 2) hn) (by norm_num)) hs',hk,ht⟩

end RenewableSelfRevision.Forcing.Odd
