import RenewableSelfRevision.Soft.Price

/-! The controlled block bound. The discarded part of the comparison
is bounded uniformly in the policy by a geometric tail times a single
unrestricted terminal moment. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve Coefficient Joint Upper MeasureTheory
open scoped Classical
variable {S A X ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
  {G : Set (ι → ℝ)} {γ T K p : ℝ} {e : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem moment (hy : Q.center o (Q.row Y) = 0) (hT : 0 < T) :
    ∃ U : ℝ, ∀ᶠ B in atTop, ∀ i, Q.expect (horizon T B) i
       (fun w => exp (Upper.score Q (Q.correct o Y) g B i w)) ≤ U := by
  obtain ⟨k,_,hk⟩ := finite_bound (fun ia : S × A => g (Q.correct o Y ia.1 ia.2))
  refine ⟨exp (T*k^2),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop k] with B hB hb i
  have hh (s a) : |(B⁻¹ • g) (Q.correct o Y s a)| ≤ B⁻¹*k := by
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)]
    exact mul_le_mul_of_nonneg_left (hk (s,a)) (inv_pos.mpr hB).le
  have hu := Q.tilt_paths (Q.correct_centered o hy) (B⁻¹ • g)
    (by rw [inv_mul_le_iff₀ hB,mul_one]; exact hb) hh (horizon T B) i
  refine hu.trans (exp_le_exp.mpr ?_)
  have hn : (horizon T B:ℝ) ≤ B^2*T := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_
  field_simp

theorem block (hy : Q.center o (Q.row Y) = 0) (hT : 0 < T)
    (hg : Geometry G γ) (hp : 0 ≤ p) (hp' : p < 1)
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    {m : ℝ} (hm : brownianMass (Q.driver o (Q.correct o Y))
      hT.le (ContinuousLinearMap.pi ℓ) g G < m) (K : ℝ) :
    ∀ᶠ B in atTop, ∀ (R : Rule S A X) (x : X → ι → ℝ),
      Rules Q R G ((1+e B)*B) K (lines ℓ Y) (marks g Y) x →
      ∀ i z v, valid Q R p B⁻¹ (horizon T B) i z v → v < m := by
  obtain ⟨ρ,hpρ,hρ⟩ := exists_between hp'
  have hρ' := hp.trans_lt hpρ
  obtain ⟨q,hρq,hq⟩ := exists_between hρ
  have hq' := hρ'.trans hρq
  obtain ⟨M,hM⟩ := uniform_visit Q (show p/ρ < 1 from (div_lt_one hρ').mpr hpρ)
  have hb (i j) := (div_le_iff₀ hρ').mp (hM i j)
  obtain ⟨C,hC⟩ := Q.finite_channels o Y (single (lines ℓ Y)) ℓ
  obtain ⟨U,hU⟩ := moment Q o Y g hy hT
  obtain ⟨m',hm',hm''⟩ := exists_between hm
  obtain ⟨L,hL⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq'.le hq).mul_const U).const_add m'
    |>.eventually_lt_const (show m'+0*U < m by simpa using hm'')).exists
  have ht := ((correction_limit Q o Y g).mul_const (m'+q^L*U)).eventually_lt_const
    (show 1*(m'+q^L*U) < m by rwa [one_mul])
  rw [← zero_margin_integral _ _ _ _ _ hg.compact.isClosed ⟨_,hg.box⟩] at hm'
  have hlim := weighted_upper Q o _ hT.le g _ (Q.correct_centered o hy)
      (relaxed_closed (ContinuousLinearMap.pi ℓ) T G) (error_limit K C M L he) hm'
  filter_upwards [hn,hU,ht,hlim,discount_absorb ρ q K M hρq,eventually_gt_atTop (0:ℝ)]
    with B heB hUB htB hlimB hd hB R x s i z v hv
  refine lt_of_le_of_lt (prefix_comparison Q o Y ℓ g hg hB heB hC hp hρ' hq' hq hb hd s L T hv) ?_
  have hcon := block_price Q o Y g (relaxed T G (ContinuousLinearMap.pi ℓ))
    (fun B => error K C M L (e B) B) hT.le B i
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (hcon.trans_le (hlimB i).le)
      (mul_le_mul_of_nonneg_left (hUB i) (pow_pos hq' _).le)) (exp_pos _).le) htB

end RenewableSelfRevision.Soft
