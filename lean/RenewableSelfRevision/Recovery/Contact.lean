import RenewableSelfRevision.Recovery.Tag
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Contact

theorem low : race 0.00045 ∈ Ioo (0.00035:ℝ) 0.00045 := by
  rw [race,repair_eq _ _ _ (by norm_num)]
  have he : exp (-(((0.00045:ℝ)+1)*2)) < 1/5 := by
    rw [exp_neg,inv_eq_one_div,one_div_lt_one_div (exp_pos _) (by norm_num : (0:ℝ) < 5)]
    have hh := exp_le_exp.mpr (by norm_num : (1:ℝ)+1 ≤ (0.00045+1)*2)
    rw [exp_add] at hh
    nlinarith [exp_one_gt_d9]
  constructor <;> linarith [exp_pos (-(((0.00045:ℝ)+1)*2))]

theorem high (he : 0 < ε) : ∃ k : ℝ, 0.00045 < k ∧ race k ∈ Ioo (1-ε/8) 1 := by
  obtain ⟨k,hk⟩ := exists_gt (max 1 (16/ε))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hk
  have hh : 0 < k+1 := by linarith
  have hg : 1/(k+1) < ε/16 :=
    (div_lt_iff₀ hh).mpr (by linarith [(div_lt_iff₀ he).mp hu])
  have ht : exp (-((k+1)*2)) ≤ 1/(k+1) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le hh (by linarith [add_one_le_exp ((k+1)*2)])
  have hz : k/(k+1) = 1-1/(k+1) := by field_simp;ring
  have hf : 0 < 1/(k+1) := by positivity
  have ha := exp_pos (-((k+1)*2))
  have hb : exp (-((k+1)*2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨k,by linarith,?_⟩
  rw [race,repair_eq _ _ _ hh,hz]
  exact ⟨by nlinarith [mul_pos hf ha],by nlinarith [mul_pos hf (sub_pos.mpr hb)]⟩

theorem exists_region {k : ℝ} (hk : 0.00045 < k) (hv : race k ∈ Ioo (1-ε/8) 1) :
    ∀ᶠ q : ℝ × ℝ × ℝ × ℝ in 𝓝 (k,0.00045,1,2),
      0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
      repair q.1 q.2.2.1 q.2.2.2 ∈ Ioo (1-ε/8) 1 ∧
      repair q.2.1 q.2.2.1 q.2.2.2 ∈ Ioo (0.00035:ℝ) 0.00045 := by
  let p := (k,(0.00045:ℝ),(1:ℝ),(2:ℝ))
  have hi {f : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hp : 0 < f p) :
      ContinuousAt (fun q => repair (f q) q.2.2.1 q.2.2.2) p := by
    have hh : ContinuousAt (fun q => f q + q.2.2.1) p := by fun_prop
    have ht : 0 < f p + p.2.2.1 := by unfold p;dsimp;unfold p at hp;linarith
    apply ContinuousAt.congr (f:=fun q => (f q)/(f q+q.2.2.1) *
      (1-exp (-((f q+q.2.2.1)*q.2.2.2)))) (by fun_prop (disch:=exact ht.ne'))
    filter_upwards [hh.eventually (lt_mem_nhds ht)] with q hq
    exact (repair_eq _ _ _ hq).symm
  have h₀ : ∀ᶠ q in 𝓝 p, 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 :=
    (continuous_const.continuousAt.eventually_lt (by fun_prop) (by norm_num [p])).and
      ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hk).and
        ((continuous_const.continuousAt.eventually_lt (by fun_prop) (by norm_num [p])).and
          (continuous_const.continuousAt.eventually_lt (by fun_prop) (by norm_num [p]))))
  filter_upwards [h₀,(hi continuous_fst (by unfold p;dsimp;linarith)).eventually
    (isOpen_Ioo.mem_nhds hv),(hi (continuous_fst.comp continuous_snd) (by norm_num [p])).eventually
    (isOpen_Ioo.mem_nhds low)] with q h h₁ h₂
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,h₁,h₂⟩

end Contact
end RenewableSelfRevision.Recovery
