import RenewableSelfRevision.Predictor.Race

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

def probe (a c u U v V z : ℝ) :=
  z * (mix u (a*V) (c*v) + mix U (a*v) (c*V))/2

def instructed (a c V z : ℝ) := z*((a+c)*V)/2

def noProbe (a c v V : ℝ) := max (a*V+a*v) (c*v+c*V)/2

theorem delayed_mix {A C p z : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hp : p ∈ Icc (0:ℝ) 1) (hz : z ≤ 1) : z*mix p A C ≤ max A C := by
  have hh : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have h := hp.1
  unfold mix
  refine (mul_le_of_le_one_left (by positivity) hz).trans ?_
  rcases le_total A C with he | he
  · rw [max_eq_right he];linarith [mul_le_mul_of_nonneg_left he hh]
  rw [max_eq_left he]
  linarith [mul_le_mul_of_nonneg_left he h]

theorem noProbe_best {a c v V : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v) (hV : 0 ≤ V) :
    (∀ p ∈ Icc (0:ℝ) 1, ∀ z ≤ (1:ℝ),
      z*mix p (a*V+a*v) (c*v+c*V)/2 ≤ noProbe a c v V) ∧
    ∃ p ∈ Icc (0:ℝ) 1, mix p (a*V+a*v) (c*v+c*V)/2 = noProbe a c v V := by
  refine ⟨fun _ hp _ hz => div_le_div_of_nonneg_right
    (delayed_mix (by positivity) (by positivity) hp hz) (by norm_num),?_⟩
  rcases le_total (a*V+a*v) (c*v+c*V) with h|h
  · exact ⟨1,by simp,by simp [mix,noProbe,max_eq_right h]⟩
  exact ⟨0,by simp,by simp [mix,noProbe,max_eq_left h]⟩

theorem probe_formula (a c u U v V z : ℝ) :
    probe a c u U v V z =
      z*(a*((1-u)*V+(1-U)*v) + c*(u*v+U*V))/2 := by
  unfold probe mix
  ring

theorem noProbe_formula (a c : ℝ) {v V : ℝ} (hv : 0 ≤ v) (hV : 0 ≤ V) :
    noProbe a c v V = max a c*(V+v)/2 := by
  unfold noProbe
  rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ V+v)]
  ring_nf

theorem probe_iff (a c u U h τ : ℝ) {v V : ℝ} (hv : 0 ≤ v) (hV : 0 ≤ V) :
    noProbe a c v V < probe a c u U v V (exp (-h*τ)) ↔
      max a c*(V+v) < exp (-h*τ)*(a*((1-u)*V+(1-U)*v) + c*(u*v+U*V)) := by
  rw [noProbe_formula _ _ hv hV,probe_formula,div_lt_div_iff_of_pos_right (by norm_num)]

theorem instructed_gap (a c u U v V : ℝ) :
    instructed a c V 1 - probe a c u U v V 1 =
      (u*(a*V-c*v)+(1-U)*(c*V-a*v))/2 := by
  rw [probe_formula,instructed]
  ring

theorem instructed_strict {a c u U v V h τ σ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hu : 0 < u) (hU : U < 1) (hl : c*v < a*V) (hh : a*v < c*V)
    (ht : 0 ≤ h) (hd : σ ≤ τ) :
    probe a c u U v V (exp (-h*τ)) < instructed a c V (exp (-h*σ)) := by
  have hg := instructed_gap a c u U v V
  have he : probe a c u U v V 1 < instructed a c V 1 :=
    sub_pos.mp (hg.symm ▸ (div_pos (add_pos (mul_pos hu (sub_pos.mpr hl))
      (mul_pos (sub_pos.mpr hU) (sub_pos.mpr hh))) (by norm_num)))
  have hb : exp (-h*τ) ≤ exp (-h*σ) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr ht))
  have hm : 0 < instructed a c V 1 := by unfold instructed;positivity
  have hs := (mul_lt_mul_of_pos_left he (exp_pos (-h*τ))).trans_le
    (mul_le_mul_of_nonneg_right hb hm.le)
  simpa only [probe,instructed,one_mul,mul_div_assoc] using hs

def favourable (a c u U v V z : ℝ) :=
  noProbe a c v V < probe a c u U v V z ∧ c*v < a*V ∧ a*v < c*V

theorem favourable_near {a c u U v V z : ℝ} {X : Type*} {l : Filter X}
    {a' c' u' U' v' V' z' : X → ℝ}
    (ha : Tendsto a' l (𝓝 a)) (hc : Tendsto c' l (𝓝 c)) (hu : Tendsto u' l (𝓝 u))
    (hU : Tendsto U' l (𝓝 U)) (hv : Tendsto v' l (𝓝 v)) (hV : Tendsto V' l (𝓝 V))
    (hz : Tendsto z' l (𝓝 z)) (h : favourable a c u U v V z) :
    ∀ᶠ x in l, favourable (a' x) (c' x) (u' x) (U' x) (v' x) (V' x) (z' x) := by
  have hh : Tendsto (fun x => noProbe (a' x) (c' x) (v' x) (V' x)) l
      (𝓝 (noProbe a c v V)) :=
    (((ha.mul hV).add (ha.mul hv)).max ((hc.mul hv).add (hc.mul hV))).div_const 2
  have hp : Tendsto (fun x => probe (a' x) (c' x) (u' x) (U' x) (v' x) (V' x) (z' x)) l
      (𝓝 (probe a c u U v V z)) :=
    (hz.mul ((((hu.const_sub 1).mul (ha.mul hV)).add (hu.mul (hc.mul hv))).add
      (((hU.const_sub 1).mul (ha.mul hv)).add (hU.mul (hc.mul hV))))).div_const 2
  exact (hh.eventually_lt hp h.1).and (((hc.mul hv).eventually_lt (ha.mul hV) h.2.1).and
    ((ha.mul hv).eventually_lt (hc.mul hV) h.2.2))

theorem favourable_limit {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : favourable a c 0 1 0 1 1 := by
  simp [favourable,probe,noProbe,mix,ha,hc]
  rw [div_lt_div_iff_of_pos_right (by norm_num)]
  exact max_lt (by linarith) (by linarith)

theorem opportunities {a c b h τ t : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : 0 < b) (hh : 0 < h) (hτ : 0 < τ) (ht : 0 < t) :
    ∀ᶠ k : ℝ in atTop, 0 < k⁻¹ ∧ k⁻¹ < k ∧
      favourable a c (repair k⁻¹ b τ) (repair k b τ)
        (repair k⁻¹ h t) (repair k h t) (exp (-k⁻¹*τ)) := by
  have he (r s : ℝ) (hr : 0 < r) :
      Tendsto (fun k : ℝ => repair k⁻¹ r s) atTop (𝓝 0) := by
    simpa [repair_zero] using repair_tendsto
      (k:=0) (h:=r) (t:=s) tendsto_inv_atTop_zero tendsto_const_nhds tendsto_const_nhds
        (by simpa)
  have hz : Tendsto (fun k : ℝ => exp (-k⁻¹*τ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      ((tendsto_inv_atTop_zero.neg).mul_const τ)
  filter_upwards [favourable_near tendsto_const_nhds tendsto_const_nhds
    (he b τ hb) (repair_large hb.le hτ) (he h t hh) (repair_large hh.le ht)
    hz (favourable_limit ha hc),eventually_gt_atTop 1] with k hk h
  exact ⟨inv_pos.mpr (by linarith),(inv_lt_one_of_one_lt₀ h).trans h,hk⟩

end RenewableSelfRevision.Predictor

