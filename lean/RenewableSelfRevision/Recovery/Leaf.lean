import RenewableSelfRevision.Recovery.Release
import RenewableSelfRevision.Hardware.Overlap
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Leaf
variable {S F r t a b d v : ℝ}

/-- The losing atom is scored at −1. v is a lower bound uniform over successful atoms. -/
theorem scored {Ω : Type*} [Fintype Ω] (m : Ω → ℝ) (live : Ω → Bool) (x : Ω → ℝ)
    (hn : ∀ i, 0 ≤ m i) (hm : ∑ i, m i = 1)
    (hl : ∀ i, live i = true → v ≤ x i) (hd : ∀ i, live i = false → x i = -1) :
    (1+v)*(∑ i, if live i then m i else 0)-1 ≤ ∑ i, m i*x i := by
  calc
    _ = ∑ i, ((1+v)*(if live i then m i else 0)-m i) := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,hm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      cases h : live i
      · simp [hd i h]
      simp only [if_true]
      linarith [mul_le_mul_of_nonneg_left (hl i h) (hn i)]

theorem catalytic (hp : 0.995 ≤ p) (hr : 0.995 ≤ r) (ht : 0.999 ≤ t)
    (hs : p*r*t*(race 50*race 5) ≤ S)
    (hv : 0.85 ≤ v) (hf : (1+v)*S-1 ≤ F)
    (ha : a ≤ 0.001 + (1-p)) (hb : b ≤ race 50*race 3 + (1-p)) :
    0.80 < S ∧ 0.48 < F ∧ a < 0.01 ∧ b < 0.75 ∧
    max a b + 0.004 < S - 0.004 ∧ 0 < F - 0.004 := by
  have hh := mul_le_mul hp hr (by norm_num) (by linarith)
  have he := mul_le_mul hh ht (by norm_num) (by linarith)
  have hg := mul_le_mul he paired.1.le (by norm_num) (by linarith)
  have h₀ : 0.80 < S := by linarith
  have h₁ : 0.48 < F := by
    linarith [mul_le_mul_of_nonneg_right (show 1.85 ≤ 1+v by linarith)
      (by linarith : 0 ≤ S)]
  have h₂ : b < 0.75 := by linarith [paired.2.2.1]
  refine ⟨h₀,h₁,by linarith,h₂,?_,by linarith⟩
  rw [←lt_sub_iff_add_lt,max_lt_iff]
  constructor <;> linarith

theorem exchange (hp : 0.995 ≤ p) (hr : 0.998 ≤ r)
    (hs : p*r*0.95 ≤ S)
    (hv : 0.1 ≤ v) (hf : (1+v)*S-1 ≤ F)
    (ha : a ≤ p*0.05 + (1-p)) :
    0.943 < S ∧ 0.93 < S - 0.004 ∧ 0.023 < F ∧ a < 0.055 ∧
    a + 0.004 < S - 0.004 ∧ 0 < F - 0.004 := by
  have hh := mul_le_mul hp hr (by norm_num) (by linarith)
  have h₀ : 0.943 < S := by linarith
  have h₁ : 0.023 < F := by
    linarith [mul_le_mul_of_nonneg_right (show 1.1 ≤ 1+v by linarith)
      (by linarith : 0 ≤ S)]
  exact ⟨h₀,by linarith,h₁,by linarith,by linarith,by linarith⟩

theorem margin {W w d : ℕ} (hw : 18 ≤ W) (hd : 10*d ≤ W+2) (hs : W ≤ w+d) :
    0.85 ≤ ((w:ℝ)+1)/(W+2) := by
  rw [le_div_iff₀ (by positivity)]
  have hh : 85*(W+2) ≤ 100*(w+1) := by omega
  have h : (85:ℝ)*(W+2) ≤ 100*(w+1) := by exact_mod_cast hh
  linarith

/-- If the socket moves, the disfavoured response at the unchanged detent
has probability at most race 50 * race 3. Empty-socket fallbacks preserve
the old, mismatched tip. -/
theorem pulse {q m n u : ℝ} (hp : p ≤ 1) (hn : 0 ≤ n)
    (h : m+n ≤ p) (hq : q ≤ 1-p)
    (ht : t ≤ 0.001) (hu : u ≤ m*(race 50*race 3) + n*t + q) :
    u ≤ race 50*race 3 + (1-p) := by
  have hh := mul_le_mul paired.2.2.2.2.le
    (race_bounds (j:=3) (by norm_num)).1.le (by norm_num) (by linarith [paired.2.2.2.2])
  linarith [mul_le_mul_of_nonneg_left (show t ≤ race 50*race 3 by linarith) hn,
    mul_le_mul_of_nonneg_right (h.trans hp) (by linarith : 0 ≤ race 50*race 3)]

end Leaf
end RenewableSelfRevision.Recovery
