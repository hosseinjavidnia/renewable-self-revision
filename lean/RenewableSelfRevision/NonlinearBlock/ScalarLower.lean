import RenewableSelfRevision.NonlinearBlock.ScalarUpper

/-! Move the width and permitted shortfall inward together. The
return unit spends part of the slack. No stock or price is reset. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock.Scalar
open Markov RobinPass Wiener Nonlinear Leak Set Filter Topology MeasureTheory
open scoped NNReal Classical
variable {ℓ a δ B u r T d : ℝ}

theorem smaller (hl : 0 < ℓ) (ha : 0 < a) (hd : ℓ*(1-a) < δ)
    (hr : r < optimum ℓ a δ) :
    ∃ u v c R : ℝ, 0 < u ∧ u < 1 ∧ v < δ ∧ 0 < c ∧
      r < optimum ℓ (u*a) v ∧ ℓ*(1-u*a) < v ∧
      ∀ z ≥ 0, c*z-R ≤ shifted ℓ (u*a) v z := by
  obtain ⟨a₀,δ₀,c,R,_,ha₀,hδ₀,hc,_,hb⟩ := slack hl ha hd
  let f := fun u : ℝ => (u*a,δ-(1-u))
  have hf : Tendsto f (𝓝[<] 1) (𝓝 (a,δ)) := by
    have h : Continuous f := by unfold f; fun_prop
    simpa [f] using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have he := ((optimum_continuous hl ha hd).tendsto.comp hf).eventually_const_lt hr
  have he' := (((hf.fst_nhds.const_sub 1).const_mul ℓ).eventually_lt hf.snd_nhds hd)
  have he'' := ((hf.fst_nhds.eventually_const_lt ha₀).and (hf.snd_nhds.eventually_const_lt hδ₀))
  obtain ⟨u,⟨⟨⟨hu,hu'⟩,h1,h2⟩,h3⟩,h4⟩ :=
    ((((he.and he').and he'').and (eventually_mem_nhdsWithin (s:=Iio (1:ℝ)))).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one)).exists
  exact ⟨u,(f u).2,c,R,h4,h3,sub_lt_self _ (sub_pos.mpr h3),hc,hu,hu',hb _ h1.le _ h2.le⟩

theorem weighted (ht : 0 < T) (v z : ℝ) :
    value X L (drain ℓ) (box a) (add_nonneg ht.le zero_le_one) d (price z) *
        Real.exp (T * (z*v)) =
    ∫ w, (returning X (drain ℓ) (box a) (add_nonneg ht.le zero_le_one) d).indicator
      (fun w => Real.exp (z*(w (Wiener.lastTime (add_nonneg ht.le zero_le_one))+T*v))) w
      ∂Wiener.window L (T+1) := by
  rw [value,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  by_cases hw : w ∈ returning X (drain ℓ) (box a) (add_nonneg ht.le zero_le_one) d
  · rw [indicator_of_mem hw,indicator_of_mem hw,terminalWeight,← Real.exp_add]
    congr 1
    change z * w _ + _ = _
    ring
  · rw [indicator_of_notMem hw,indicator_of_notMem hw,zero_mul]

theorem lower (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (hd : ℓ*(1-a) < δ)
    (hr : r < optimum ℓ a δ) :
    Upper.OrderedLower Q.weightPath (fixed ℓ a δ) 0 r := by
  obtain ⟨u,v,c,D,hu,hu',hv,hc,hp,hd',hb⟩ := smaller hl ha hd hr
  let d := (1-u)*a/4
  have hd0 : 0 < d := div_pos (mul_pos (sub_pos.mpr hu') ha) (by norm_num)
  obtain ⟨T,q,ht,hq,hq',hh⟩ := priced X L (drain_lip hl.le) (drain_nonexpansive hl.le)
    (guard ha ha') hu hu' hd0 (by unfold d; linarith) Leak.rank (drain_ordered hl.le)
    hc hp 1 D zero_le_one
  have ht' : 0 < T+1 := by positivity
  have hδ : 0 < δ := lt_of_le_of_lt (mul_nonneg hl.le (sub_nonneg.mpr ha')) hd
  have hm : T*v < δ*(T+1) := by nlinarith
  have he := Shortfall.lower ht' hm hq (op X ht'.le) (ℓ:=ℓ) (a:=a) (δ:=δ) (r:=r) (G:=returning X (drain ℓ) (box a) ht'.le d)
  have hx : ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop,
      Real.exp (n*(r/B^2)) ≤ Q.probability n () (test ℓ a B δ ()) := by
    refine he ?_ (usable_word hl ha ha' ht' hd0) hq'
    intro z hz
    refine le_trans (hh z (z*v) (price z) hz ?_ ?_ ?_) (weighted ht v z).le
    · simp [price,norm_smul,Real.norm_of_nonneg hz]
    · rw [box_scale a hu]
      exact (Leak.minimum hl (mul_pos hu ha) hd').2 z hz
    · rw [box_scale a hu]
      exact hb z hz
  filter_upwards [hx] with B hB
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [hB] with n hn i
  rw [zero_add]
  apply hn.trans_eq
  simp [Law.probability,Law.expect,Upper.mass,fixed,smul_eq_mul,mul_ite]

end RenewableSelfRevision.NonlinearBlock.Scalar
