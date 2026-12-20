import RenewableSelfRevision.Supply.Passive

noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Formation Set
variable {g c h l x : ℝ}

theorem drive_box (hg : g ∈ Icc (0.99:ℝ) 1) (hc : c ∈ Icc (0.999:ℝ) 1)
    (hh : h ∈ Icc (0.999:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 0.001)
    (hx : |x-aligned g c h l| ≤ 0.001) : x ∈ Ioo (0.40:ℝ) 0.42 := by
  obtain ⟨ha,hb,hd,_,hf⟩ := paired
  obtain ⟨hk,hm⟩ := abs_le.mp hx
  unfold aligned at hk hm
  have hp := mul_le_mul hg.1 hc.1 (by norm_num) (by linarith [hg.1])
  have hu : g*c ≤ 1 := mul_le_one₀ hg.2 (by linarith [hc.1]) hc.2
  have hp' : 0 < race 50*race 3 := mul_pos (by linarith)
    (by linarith [(race_bounds (j:=3) (by norm_num)).1])
  have hs := mul_le_mul hh.1 ha.le (by norm_num) (by linarith [hh.1])
  have hv := mul_nonneg hl.1 hp'.le
  have ht := add_le_add (mul_le_mul hh.2 hb.le (by linarith) zero_le_one)
    (mul_le_mul hl.2 hd.le hp'.le (by norm_num))
  constructor
  · linarith [mul_le_mul hp (add_le_add hs hv) (by norm_num) (by linarith)]
  linarith [mul_le_mul hu ht (by linarith) zero_le_one]

theorem drive_exchange (hg : g ∈ Icc (0.99:ℝ) 1) (hc : c ∈ Icc (0.998:ℝ) 1)
    (hx : |x-g*c/2| < 0.001) : x ∈ Ioo (0.49:ℝ) 0.501 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  constructor
  · linarith [mul_le_mul hg.1 hc.1 (by norm_num) (by linarith [hg.1])]
  linarith [mul_le_one₀ hg.2 (by linarith [hc.1]) hc.2]

end RenewableSelfRevision.Supply.Inlet
