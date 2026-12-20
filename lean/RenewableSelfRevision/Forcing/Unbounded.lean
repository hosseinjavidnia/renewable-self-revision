import RenewableSelfRevision.Forcing.Tail
import RenewableSelfRevision.Forcing.Boundary

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

variable {s r b : ℝ}

theorem large (hs : 0 < s) (k : ℝ) :
    ∃ (b p : ℝ), p ∈ Set.Ioo (0:ℝ) 1 ∧ p*price b = s ∧ k < p*b^2-s^2 := by
  obtain ⟨b,hb⟩ := exists_gt (max (max 1 (s/bias 1)) ((k+s^2)/s))
  rw [max_lt_iff,max_lt_iff] at hb
  have hb' : 0 < b := one_pos.trans hb.1.1
  have hu : s < price b :=
    ((div_lt_iff₀ (bias_pos one_pos)).mp hb.1.2).trans
      (mul_lt_mul_of_pos_left (bias_mono hb.1.1) hb')
  let p := s / price b
  have ht := hs.trans hu
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hs ht,(div_lt_one ht).mpr hu⟩
  have he : p*price b = s := div_mul_cancel₀ _ ht.ne'
  have hl : price b < b := mul_lt_of_lt_one_right hb' (Opposed.upper b).2
  have hx : s < p*b := he.symm.trans_lt (mul_lt_mul_of_pos_left hl hp.1)
  exact ⟨b,p,hp,he,by linarith only [(div_lt_iff₀ hs).mp hb.2,
    mul_lt_mul_of_pos_right hx hb']⟩

/-- At fixed positive dimensionless mean and fixed reference success mass,
the critical loss divided by that mean has no finite upper envelope. -/
theorem unbounded (hr : r ∈ Set.Ioc (0:ℝ) 1) (hs : 0 < s) (K : ℝ) :
    ∃ (M : Block Unit (Option Bool)) (W : Unit → Option Bool → ℝ)
      (C : Calibrated M M 1 W) (L : ℝ),
      Swaps C.toMatch ∧ (∑ x, M.p () x) = r ∧ M.localMean W () = s ∧
      Tendsto (fun B => loss M (store M W s) () B / s) atTop (𝓝 L) ∧ K < L := by
  obtain ⟨b,p,hp,he,hl⟩ := large hs (max 0 (K*s*8/π^2))
  rw [max_lt_iff] at hl
  obtain ⟨hm,hv⟩ := Tail.exact_moments hr hp b
  rw [he] at hm hv
  have he' := (port_limit _ () _ (hl.1.trans_eq hv.symm)).div_const s
  rw [hm,hv] at he'
  refine ⟨_,_,Tail.same hr hp b,_,Tail.swap hr hp b,Tail.probability hr hp b,hm,he',?_⟩
  rw [lt_div_iff₀ hs,lt_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm (π^2)]
  exact (div_lt_iff₀ (by positivity : 0 < π^2)).mp hl.2

end RenewableSelfRevision.Forcing
