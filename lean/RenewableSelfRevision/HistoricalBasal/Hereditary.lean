import RenewableSelfRevision.HistoricalBasal.Scale
import RenewableSelfRevision.HistoricalCore.H03_H04

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Hereditary
open Real Renewal Filter Topology
variable {u b c q d m p : ℝ}

def mean (q u b d : ℝ) := q*u*b/(d*(b+u+d))
def start (q u b d : ℝ) := q*b*(u+d)/(d*(b+u+d))

theorem moments (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    {x y : ℝ} (hx : x = u/(u+d)*y) (hy : y = b/(b+d)*(q+x)) :
    x = mean q u b d ∧ y = start q u b d := by
  rw [hx] at hy
  have he : y = start q u b d := by
    unfold start
    field_simp at hy ⊢
    linarith
  exact ⟨by rw [hx,he,start,mean];field_simp,he⟩

theorem differential (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < q) (hc : b < c) : mean q u b d < mean q u c d := by
  have hp := hb.trans hc
  unfold mean
  field_simp
  nlinarith

theorem example_means : mean (9/10) 10 10 1 = 30/7 ∧ mean (9/10) 10 1 1 = 3/4 := by
  norm_num [mean]

theorem catalyst : Scale.pass (1/4) 1 10 (1/10) := by
  refine ⟨by norm_num,by linarith [add_one_le_exp (-(1*(1/10)))],?_⟩
  rw [pulse_eq _ (by norm_num) (by norm_num),neg_mul,exp_neg]
  have h : (exp ((10+1)*(1/10)))⁻¹ < 1/2 := by
    rw [inv_lt_iff_one_lt_mul₀ (exp_pos _)]; linarith [add_one_le_exp ((10+1)*(1/10))]
  linarith

/-- Starting uncharged, the first complete cycle can contribute one
faithful birth and returns the parent uncharged even on a mutation. -/
def pg (m x : ℝ) := 1/(1+m*(1-x))
theorem rational (hu : 0 < u) (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < q) {x z : ℝ} (hx : x ≤ 1)
    (hz : z = 1-u/(u+d)*(b/(b+d)) + u/(u+d)*(b/(b+d))*(1-q+q*x)*z) :
    z = pg (mean q u b d) x := by
  have hd' : 0 < 1+mean q u b d*(1-x) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by unfold mean; positivity) (sub_nonneg.mpr hx))
  rw [pg,eq_div_iff hd'.ne']
  unfold mean
  field_simp at hz ⊢
  linarith

theorem forest (hm : 1 < m) (x : ℕ → ℝ) (hz : x 0=0)
    (h : ∀ n,x (n+1)=pg m (x n)) (n : ℕ) :
    x n ≤ 1/m ∧ 1/m < 1 := by
  have hp : 0 < m := by linarith
  have hh : 1/m < 1 := by rw [div_lt_iff₀ hp]; linarith
  refine ⟨?_,hh⟩
  induction n with
  | zero => rw [hz]; positivity
  | succ n ih =>
    rw [h,pg]
    apply one_div_le_one_div_of_le hp
    rw [le_div_iff₀ hp] at ih
    linarith

theorem epoch (hp : 1/2 < p) (hu : p ≤ 1) (x : ℕ → ℝ) (hz : x 0=0)
    (h : ∀ n,x (n+1)=1-p+p*(x n)^2) (n : ℕ) : x n ≤ (1-p)/p ∧ (1-p)/p < 1 := by
  have hq : 0 < p := by linarith
  have h0 : 0 ≤ (1-p)/p := div_nonneg (sub_nonneg.mpr hu) hq.le
  refine ⟨?_,by rw [div_lt_iff₀ hq]; linarith⟩
  suffices 0 ≤ x n ∧ x n ≤ (1-p)/p from this.2
  induction n with
  | zero => rw [hz];exact ⟨le_rfl,h0⟩
  | succ n ih =>
    rw [h]
    refine ⟨add_nonneg (by linarith) (by positivity),?_⟩
    have hh := pow_le_pow_left₀ ih.1 ih.2 2
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hq.le)).trans_eq (by field_simp;ring)

theorem fast {D L : ℝ} (hd : 0 ≤ D) (hl : 0 < L) :
    Tendsto (fun r => pulse r D L) atTop (𝓝 1) := by
  have he : Tendsto (fun r : ℝ => -(r+D)*L) atTop atBot := by
    simp_rw [neg_mul]
    exact tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right _ D tendsto_id).atTop_mul_const hl)
  have hz : Tendsto (fun r : ℝ => D/(r+D)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ D tendsto_id)
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub hz).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_exp_atBot.comp he))
  simp only [sub_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,pulse_eq L hr hd]
  rw [show 1-D/(r+D) = r/(r+D) by field_simp;ring]

theorem startup {I : Type*} [Fintype I] (D L : I → ℝ) (S H : ℝ)
    (hd : ∀ i,0 ≤ D i) (hl : ∀ i,0 < L i) :
    ∀ᶠ r : ℝ in atTop, 0 < r ∧ 1/2 < exp (-2*(1/r)*H-2*(1/r)*S) *
      ∏ i,pulse r (D i) (L i) := by
  have hx : Tendsto (fun r : ℝ => exp (-2*(1/r)*H-2*(1/r)*S)) atTop (𝓝 1) := by
    have ht := tendsto_const_nhds (x:=(-2:ℝ)) |>.mul ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
    simpa [sub_eq_add_neg] using (((ht.mul_const H).add (ht.mul_const S)).rexp)
  have hp : Tendsto (fun r : ℝ => ∏ i,pulse r (D i) (L i)) atTop (𝓝 1) := by
    simpa using tendsto_finset_prod Finset.univ (fun i _ => fast (hd i) (hl i))
  exact (eventually_gt_atTop 0).and ((hx.mul hp).eventually (lt_mem_nhds (by norm_num)))

end RenewableSelfRevision.HistoricalBasal.Hereditary
