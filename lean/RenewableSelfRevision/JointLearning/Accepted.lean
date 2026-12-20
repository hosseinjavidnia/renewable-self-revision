import RenewableSelfRevision.Commit.Loss

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit

theorem detent {s b q : ℝ} (hs : |s|=1) (hb : 0 < s*b) (hq : 0 < q) :
    let α := 2*q/|b|
    0 < α ∧ s*q + -α*b = -s*q ∧ α*b^2 = 2*q*|b| := by
  have he : |b| = s*b := by simpa [abs_mul,hs] using abs_of_pos hb
  have h : 0 < |b| := he.symm ▸ hb
  have hs' : s^2 = 1 := by rw [←sq_abs,hs,one_pow]
  refine ⟨by positivity,?_,?_⟩
  · rw [neg_mul,div_mul_eq_mul_div,←sub_eq_add_neg,sub_eq_iff_eq_add,
      add_comm,eq_comm,←eq_sub_iff_add_eq,div_eq_iff h.ne']
    rw [he]
    linear_combination -2*q*b*hs'
  rw [div_mul_eq_mul_div,div_eq_iff h.ne',mul_assoc (2*q),←sq,sq_abs]

theorem accepted (w b j k : Four) (x u : V) {s q : ℝ}
    (hs : |s|=1) (hq : 0 < q) (hx : x true = s*q) (hu : u false = 0)
    (hj : 0 < gradient w j) (hk : 0 < s * gradient w k)
    (p c a z : ℝ) (hp : 4 < dist p c) (ha : 4 < dist a p) (hb : 4 < dist a c)
    (hz : 1 ≤ dist z p) (hw : 1 ≤ dist z c) :
    let α := 2*q/|gradient w k|
    let g := rateRow w j k
    let d₀ := (-α) • g
    let d := P d₀
    let F := loss w b j k x 0
    let T := Learning.residual (node p) (node c) (u-d) (d₀-d)
    let T' := Learning.residual (node p) (node c) (u-d) (0:V)
    (x+d) true = -s*q ∧ (x+d) false = x false ∧
    d₀ false < 0 ∧ F x - F (x+d₀) = α*((gradient w j)^2+(gradient w k)^2) ∧
    F x - F (x+d) = 2*q*|gradient w k| ∧
    (F x - F (x+d))/(F x - F (x+d₀)) = fraction A P g ∧
    fraction A P g ∈ Set.Ioo 0 1 ∧
    x+d+T c = x+d₀ ∧ x+d+T p = x+u ∧ x+d+T a = x+d ∧
    x+d+T' p = x+u ∧ T' z = 0 ∧
    (∀ C h t (r : ℝ), behaviour C h t (x+r • d) = behaviour C h t x) := by
  intro α g d₀ d F T T'
  obtain ⟨hα,hx',hg⟩ := detent hs hk hq
  have hn : gradient w k ≠ 0 := by intro h;rw [h,mul_zero] at hk;exact lt_irrefl _ hk
  obtain ⟨hd,h0,ht,hf,hg',hr,_,hκ⟩ := comparator w b j k x 0 x α hα hj hn
  change d false = 0 at hd
  change d true = -α * gradient w k at ht
  obtain ⟨hc,he,hf',_,ho,hi⟩ := endpoints p c a hp ha hb x u 0 d₀ d hu hd
  rw [zero_add] at hc he hf' hi
  have hc' : Learning.residual (node p) (node c) u 0 c = 0 := by
    simp [Learning.residual,remote (show 1 ≤ dist c p by rw [dist_comm];linarith)]
  have he' : Learning.residual (node p) (node c) u 0 p = u := by simp [Learning.residual]
  rw [hc',add_zero] at hc
  rw [he'] at he
  refine ⟨by rwa [PiLp.add_apply,hx,ht],by simp [hd],h0,hf,hg'.trans hg,hr,hκ,hc,he,hf',
    ?_,?_,?_⟩
  · unfold T'
    rw [hi p (by linarith)]
    exact he
  · unfold T'
    rw [hi z hw]
    simpa using (ho z hz hw).1
  intro C h t r
  simp [behaviour,hd]

end RenewableSelfRevision.JointLearning

