import RenewableSelfRevision.Latches.Scale
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical

namespace Scaling
variable {p : Rates} {W u m C β : ℝ}

theorem sensitivity_bound (p : Rates) (α β : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ W ≥ (0:ℝ), ∀ i, |sensitivity (withCap p W) α β i| ≤ M := by
  let c := |α*p.b1+β*p.b2|
  refine ⟨c+|α/2|+|β/2|,by unfold c;positivity,?_⟩
  intro W hw i
  have hc : 0 ≤ c := abs_nonneg _
  have hx := abs_nonneg (α/2)
  have hy := abs_nonneg (β/2)
  fin_cases i
  · change |-(α*p.b1+β*p.b2)/(W+2)| ≤ _
    rw [abs_div,abs_neg,abs_of_pos (by linarith : 0 < W+2)]
    exact (div_le_self hc (by linarith : 1 ≤ W+2)).trans (by linarith)
  · change |(0:ℝ)| ≤ _
    rw [abs_zero];linarith
  · change |α/2| ≤ _
    linarith
  · change |β/2| ≤ _
    linarith

def forecast (W : ℝ) := 1/W^2
def reading (p : Rates) (u : ℝ) (L J : Fin 4 → ℝ) :=
  gradient (weights u (shortfall (start p) L)) J

theorem gradient_error (hu : Urgent p) (hc : 0 < C) (α β : ℝ) :
    ∃ E ≥ (0:ℝ), ∀ᶠ W : ℝ in atTop, let t := forecast W; let r := withCap p W
      ∀ u ∈ Icc (0:ℝ) 1, ∀ B L J,
      rows r α β C t B J → (∀ i, 0 ≤ B i-L i ∧ B i-L i ≤ t^2) →
      |reading r u L J - t*(u/baseMass r*leadingGradient r α β)| ≤ E*t^2 := by
  obtain ⟨M,hm,hM⟩ := sensitivity_bound p α β
  have hf := funded hu
  let E := C + M * (8*(C+1)/floorWork p)
  have h : Tendsto (fun W : ℝ => 4*(C+1)*forecast W) atTop (𝓝 0) := by
    simp only [forecast,←mul_div_assoc]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine ⟨E,by unfold E;positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (gt_mem_nhds hf)] with W hw ha
  intro t r u hv B L J hj hl
  have ht : 0 < t := by unfold t forecast; positivity
  have hp := mass_pos (admissible hu W) hw.le
  have hb : floorWork p ≤ baseMass r := (mass hu hw.le).2.1
  have he := measured (p:=r) hv ht (shortfall_nonneg _ _) hp hc.le hm
    (fun i => (hj i).2) (hM W hw.le) (short_bound ht (fun i => (hj i).1) hl)
    (lt_of_lt_of_le ha hb)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hf hb) hm)

theorem signed_error {a b s e : ℝ} (h : |a-b| ≤ e) (hs : |s| = 1) :
    s*b-e ≤ s*a := by
  have ha := mul_le_mul_of_nonneg_left h (abs_nonneg s)
  rw [←abs_mul,hs,one_mul,mul_sub,abs_le] at ha
  linarith [ha.1]

theorem scale (hu : Urgent p) (hm : 0 < m) (hb : β ≠ 0) (hc : 0 < C) :
    ∃ G > (0:ℝ), ∀ᶠ W : ℝ in atTop, let t := forecast W; let r := withCap p W
      ∀ u ∈ Icc m 1, ∀ B L J K,
      rows r 1 0 C t B J → rows r 0 β C t B K →
      (∀ i, 0 ≤ B i-L i ∧ B i-L i ≤ t^2) →
      G/W^3 ≤ reading r u L J ∧ G/W^2 ≤ -(β/|β|)*reading r u L K := by
  obtain ⟨G,hg,hh⟩ := margins hu hm hb
  obtain ⟨E,he,hE⟩ := gradient_error hu hc 1 0
  obtain ⟨F,hf,hF⟩ := gradient_error hu hc 0 β
  refine ⟨G/2,by positivity,?_⟩
  filter_upwards [hh,hE,hF,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*E/G),eventually_ge_atTop (2*F/G)] with W hl he' hf' hw hwe hwf
  intro t r u hv B L J K hj hk hq
  have hw' : 0 < W := by linarith
  have ht : 0 < t := by unfold t forecast; positivity
  have hv' : u ∈ Icc (0:ℝ) 1 := ⟨hm.le.trans hv.1,hv.2⟩
  have ha := he' u hv' B L J hj hq
  have hd := hf' u hv' B L K hk hq
  obtain ⟨hx,hy⟩ := hl u hv.1
  constructor
  · have hh' : G/2/W^3 + E*t^2 ≤ t*(G/W) := by
      unfold t forecast
      field_simp
      linarith [(div_le_iff₀ hg).mp hwe]
    have hn := (abs_le.mp ha).1
    change -(E*t^2) ≤ reading r u L J - t*(u/baseMass r*leadingGradient r 1 0) at hn
    linarith only [hn,hh',mul_le_mul_of_nonneg_left hx ht.le]
  have hs : |-(β/|β|)| = 1 := by rw [abs_neg,abs_div,abs_abs,div_self (abs_ne_zero.mpr hb)]
  have he'' := signed_error hd hs
  have hh' : G/2/W^2 + F*t^2 ≤ t*G := by
    unfold t forecast
    field_simp
    linarith [(div_le_iff₀ hg).mp hwf,
      mul_le_mul_of_nonneg_right (show W ≤ W^2 by nlinarith) hg.le]
  refine le_trans ?_ he''
  rw [mul_left_comm]
  exact le_sub_iff_add_le.mpr (hh'.trans (mul_le_mul_of_nonneg_left hy ht.le))

end Scaling
end RenewableSelfRevision.Latches
