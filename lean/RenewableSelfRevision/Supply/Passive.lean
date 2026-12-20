import RenewableSelfRevision.Formation.Races
import RenewableSelfRevision.Supply.Outlay

noncomputable section
namespace RenewableSelfRevision.Supply
open Formation Filter Topology Set
open scoped Classical
variable {g c h l ε x y : ℝ}

def aligned (g c h l : ℝ) :=
  g*c*(h*(race 50*race 5)+l*(race 50*race 3))/2

theorem passive_value (g c h l : ℝ) :
    aligned g c h l - aligned g c l h =
    g*c*race 50*(h-l)*(race 5-race 3)/2 := by
  unfold aligned
  ring

theorem passive_gap (hg : 0 < g) (hc : 0 < c) (hl : l < h)
    (hx : |x - aligned g c h l| ≤ ε) (hy : |y - aligned g c l h| ≤ ε)
    (he : 2*ε < g*c*race 50*(h-l)*(race 5-race 3)/2) :
    0 < g*c*race 50*(h-l)*(race 5-race 3)/2 ∧ y < x := by
  obtain ⟨_,_,_,hp,hq⟩ := paired
  have ha := sub_pos.mpr hl
  have hr : 0 < race 50 := by linarith
  have hh : 0 < race 5 - race 3 := by linarith
  exact ⟨by positivity,by linarith [passive_value g c h l,(abs_le.mp hx).1,(abs_le.mp hy).2]⟩

theorem passive_box (hg : g ∈ Icc (0.995:ℝ) 1) (hc : c ∈ Icc (0.999:ℝ) 1)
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

theorem passive_exchange (hg : g ∈ Icc (0.995:ℝ) 1) (hc : c ∈ Icc (0.998:ℝ) 1)
    (hx : |x-g*c/2| < 0.001) : x ∈ Ioo (0.49:ℝ) 0.501 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  constructor
  · linarith [mul_le_mul hg.1 hc.1 (by norm_num) (by linarith [hg.1])]
  linarith [mul_le_one₀ hg.2 (by linarith [hc.1]) hc.2]

theorem coupled_rows {a b u : ℝ} (ha : a ∈ Icc (0:ℝ) ε) (hb : b ∈ Icc (0:ℝ) ε)
    (hx : x = u+a) (hy : y = u+b) : |x-y| ≤ ε :=
  abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

end RenewableSelfRevision.Supply
