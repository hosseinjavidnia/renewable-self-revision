import RenewableSelfRevision.Latches.Bounds
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical

namespace Scaling
variable {p : Rates} {W u m C β : ℝ}

def floorWork (p : Rates) := 2*p.h+p.d

def total (p : Rates) := maxWork p + decline p 1 + decline p 3

theorem admissible (hu : Urgent p) (W : ℝ) : Urgent (withCap p W) :=
  ⟨hu.debit1,hu.debit2,hu.positive2,hu.slow,hu.fast⟩

theorem funded (hu : Urgent p) : 0 < floorWork p := by
  unfold floorWork;linarith [hu.slow,hu.positive2]

theorem mass (hu : Urgent p) (hw : 0 ≤ W) :
    floorWork p ≤ decline (withCap p W) 0 ∧
    floorWork p ≤ baseMass (withCap p W) ∧ baseMass (withCap p W) ≤ total p := by
  obtain ⟨h0,hb,h1,h2,h3⟩ := urgent_coefficients (admissible hu W) hw
  have hw' : 0 < W+2 := by linarith
  have h : floorWork p ≤ decline (withCap p W) 0 := by
    have hh := funded hu
    have ha := hu.debit1
    have hd := hu.debit2
    have hr := hu.positive2
    have hk : 0 < p.r1 := by linarith [hu.slow,hu.fast]
    change floorWork p ≤ (p.r1*p.b1+p.r2*p.b2)/(W+2)+floorWork p*(1+(W+1)/(W+2))
    rw [mul_add,mul_one]
    linarith [show 0 ≤ (p.r1*p.b1+p.r2*p.b2)/(W+2) by positivity,
      show 0 ≤ floorWork p*((W+1)/(W+2)) by positivity]
  have hs : baseMass (withCap p W) = decline (withCap p W) 0 +
      decline (withCap p W) 1 + decline (withCap p W) 3 := by
    let r := withCap p W
    change (∑ i,coeff r i) = _
    rw [Fin.sum_univ_four]
    unfold coeff
    rw [max_eq_right h0.le,max_eq_right h1.le,max_eq_left h2.le,max_eq_right h3.le,add_zero]
  rw [hs]
  exact ⟨h,by linarith,add_le_add (add_le_add hb le_rfl) le_rfl⟩

theorem price_pos (hu : Urgent p) : 0 < total p :=
  (funded hu).trans_le ((mass hu (le_refl 0)).2.1.trans (mass hu (le_refl 0)).2.2)

theorem margins (hu : Urgent p) (hm : 0 < m) (hb : β ≠ 0) :
    ∃ G > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ u ≥ m, let r := withCap p W
      G/W ≤ u/baseMass r*leadingGradient r 1 0 ∧
      G ≤ -(β/|β|)*(u/baseMass r*leadingGradient r 0 β) := by
  have h1 := funded hu
  have h2 := price_pos hu
  have h3 : 0 < decline p 3 := (urgent_coefficients (admissible hu 0) le_rfl).2.2.2.2
  have h4 := hu.debit1
  let c := m*floorWork p*p.b1/(2*total p)
  let d := m*|β|/total p*(decline p 3/4)
  have hc : 0 < c := by unfold c;positivity
  have hd : 0 < d := by unfold d;positivity
  have hh : Tendsto (fun W : ℝ => maxWork p*p.b2/(W+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hh.eventually
    (gt_mem_nhds (show 0 < decline p 3/4 by positivity))] with W hw he
  intro u hmu
  let r := withCap p W
  have hw' : 0 < W := by linarith
  have he' : maxWork p*p.b2/(W+2) < decline p 3/4 := he
  have hp := admissible hu W
  obtain ⟨ha,_,ht⟩ := mass hu hw'.le
  have hq : decline r 0 ≤ maxWork p := (urgent_coefficients hp hw'.le).2.1
  have hz : 0 < decline p 3/2 - maxWork p*p.b2/(W+2) := by linarith
  obtain ⟨ha',hd'⟩ := fixed_lower (p:=r) hmu hm hp hw'.le ha
    (show decline p 3 ≤ decline r 3 from le_rfl) hq ht (abs_pos.mpr hb)
    (le_refl |β|) hz
  have hw'' : 0 < W+2 := by linarith
  constructor
  · apply le_trans _ ha'
    apply le_trans (div_le_div_of_nonneg_right (min_le_left c d) hw'.le)
    change c/W ≤ m*floorWork p*p.b1/(total p*(W+2))
    unfold c
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hl : largeCap r := ⟨hw'.le,lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq hu.debit2.le) hw''.le) (show maxWork p*p.b2/(W+2) < decline p 3/2 by linarith)⟩
  have hn := second_sign hp hl (σ := -β) (β := β) (by nlinarith [sq_pos_of_ne_zero hb])
  have hv := mul_pos (div_pos (hm.trans_le hmu) (mass_pos hp hw'.le)) hn
  let x := u/baseMass r * leadingGradient r 0 β
  have hx : 0 < -β*x := by unfold x;convert hv using 1;ring
  have heq : -(β/|β|)*x = |x| := by
    rw [←neg_div,div_mul_eq_mul_div,← abs_of_pos hx,abs_mul,abs_neg]
    field_simp
  rw [heq]
  apply le_trans (min_le_right c d)
  apply le_trans _ hd'
  unfold d
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change decline p 3/4 ≤ decline p 3/2-maxWork p*p.b2/(W+2)
  linarith

end Scaling
end RenewableSelfRevision.Latches
