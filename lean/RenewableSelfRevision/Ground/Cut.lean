import RenewableSelfRevision.Ground.Form

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

def lift (f g : Trial G) (t : ℝ) :=
  blend (show (0:ℝ) ≤ 1 by norm_num) (sq_nonneg t) f.amp g.amp

def change (f g : Trial G) (t : ℝ) := t⁻¹ • (lift f g t - f.amp)

theorem lift_grad (g : Trial G) (hv : ∀ i, 0 < v i) (f : Trial G) (t : ℝ) :
    ∃ d, HasGrad (lift f g t) d ∧ energy v d ≤ cost v f + t^2 * cost v g := by
  choose d hd he using fun i => blend_diff (show (0:ℝ) ≤ 1 by norm_num)
    (sq_nonneg t) f g i
  refine ⟨d,hd,?_⟩
  unfold cost energy
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (he i) (half_pos (hv i)).le).trans_eq (by ring)

theorem lift_dom (f g : Trial G) (t : ℝ) : f.amp ≤ lift f g t := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [blend_ae (show (0:ℝ) ≤ 1 by norm_num) (sq_nonneg t) f.amp g.amp]
    with a he
  unfold lift
  rw [he]
  exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (g.amp a))])

theorem change_grad (hv : ∀ i, 0 < v i) (hf : Lowest v f) (g : Trial G) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasGrad (change f g t) d ∧ energy v d ≤ 2 * cost v g := by
  obtain ⟨d,hd,he⟩ := lift_grad g hv f t
  have hs : supported G (lift f g t) :=
    blend_supported _ _ _ _ f.support g.support
  have hm := signed_lower hv hf (add_support hs f.support) (hd.add (show HasGrad _ _ from f.deriv))
  have hl : 4 ≤ ‖lift f g t + f.amp‖^2 := by
    have hu : ‖f.amp+f.amp‖ ≤ ‖lift f g t + f.amp‖ :=
      norm_le_norm_of_abs_le_abs ((abs_of_nonneg (add_nonneg f.nn f.nn)).trans_le
        ((add_le_add_right (lift_dom f g t) _).trans (le_abs_self _)))
    rw [← two_smul ℝ f.amp,norm_smul,Real.norm_eq_abs,f.unit] at hu
    norm_num at hu
    nlinarith
  have hce := mul_le_mul_of_nonneg_left hl (show 0 ≤ cost v f from energy_nn hv _)
  have he' : energy v (d-f.diff) ≤ t^2 * (2*cost v g) := by
    have hh := par_energy v d f.diff
    unfold cost at *
    linarith
  refine ⟨t⁻¹ • (d-f.diff),(hd.sub (show HasGrad _ _ from f.deriv)).smul _,?_⟩
  rw [scale_energy,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht)]
  exact he'

theorem change_move (hv : ∀ i, 0 < v i) (hf : Lowest v f) (g : Trial G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : ι → ℝ, 0 ≤ u →
       ‖ahead u (change f g t)-change f g t‖ ≤ ‖u‖*C := by
  obtain ⟨K,hK⟩ := bounded_derivs hv (2*cost v g)
  refine ⟨∑ _ : ι, |K|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro t ht u hu
  obtain ⟨d,hd,he⟩ := change_grad hv hf g ht
  rw [Finset.mul_sum]
  refine (ahead_sum hu _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((coord i).bound (hd i) (hu i)).trans (mul_le_mul ((le_abs_self _).trans
    (norm_le_pi_norm u i)) ((hK d he i).trans (le_abs_self _)) (norm_nonneg _) (norm_nonneg _))

def ratio (t a b : ℝ) := t⁻¹*(combine 1 (t^2) a b-a)

theorem ratio_nonneg {t a b : ℝ} (ht : 0 < t) : 0 ≤ ratio t a b := by
  apply mul_nonneg (inv_nonneg.mpr ht.le)
  exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg b)]))

theorem ratio_bound {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratio t a b ≤ b := by
  rw [ratio,inv_mul_le_iff₀ ht,sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (by positivity)
  rw [combine_sq zero_le_one (sq_nonneg _)]
  nlinarith [mul_nonneg (mul_nonneg ht.le hb) ha]

theorem ratio_zero {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) : ratio t 0 b = b := by
  rw [ratio,combine,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,← mul_pow,
    Real.sqrt_sq (mul_nonneg ht.le hb),sub_zero,inv_mul_cancel_left₀ ht.ne']

theorem ratio_small {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ratio t a b ≤ t*b^2/a := by
  have hh : a ≤ combine 1 (t^2) a b :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg b)])
  have hz : (combine 1 (t^2) a b - a)*a ≤ t^2*b^2 := by
    nlinarith [combine_sq (show (0:ℝ) ≤ 1 by norm_num) (sq_nonneg t) a b,
      mul_nonneg (sub_nonneg.mpr hh) (ha.le.trans hh)]
  rw [ratio, le_div_iff₀ ha, mul_assoc,inv_mul_le_iff₀ ht]
  linarith

def nullSet (f : Trial G) := {a | f.amp a = 0}

theorem null_meas (f : Trial G) : MeasurableSet (nullSet f) :=
  measurableSet_eq_fun (Lp.stronglyMeasurable f.amp).measurable measurable_const

def zeroCut (f g : Trial G) := mask (null_meas f) g.amp

def mesh (n : ℕ) := 1/(n+1:ℝ)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem change_ae (f g : Trial G) (t : ℝ) :
    ⇑(change f g t) =ᵐ[volume] fun a => ratio t (f.amp a) (g.amp a) := by
  filter_upwards [Lp.coeFn_smul t⁻¹ (lift f g t-f.amp),Lp.coeFn_sub (lift f g t) f.amp,
      blend_ae (show (0:ℝ) ≤ 1 by norm_num) (sq_nonneg t) f.amp g.amp] with a hs hd hb
  rw [change,hs,Pi.smul_apply,hd,Pi.sub_apply,lift,hb]
  rfl

theorem zeroCut_limit (f g : Trial G) :
    Tendsto (fun n => change f g (mesh n)) atTop (𝓝 (zeroCut f g)) := by
  let R := fun n => change f g (mesh n)-zeroCut f g
  have hh : ∀ᵐ a ∂volume, (∀ n, R n a =
       ratio (mesh n) (f.amp a) (g.amp a) - if f.amp a=0 then g.amp a else 0) ∧
       0 ≤ f.amp a ∧ 0 ≤ g.amp a := by
    have hu := ae_all_iff.mpr fun n => (change_ae f g (mesh n)).and
      (Lp.coeFn_sub (change f g (mesh n)) (zeroCut f g))
    filter_upwards [hu,mask_ae (null_meas f) g.amp,(Lp.coeFn_nonneg _).mpr f.nn,
      (Lp.coeFn_nonneg _).mpr g.nn] with a he hm hf hg
    refine ⟨fun n => ?_,hf,hg⟩
    unfold R
    rw [(he n).2,Pi.sub_apply,(he n).1,zeroCut,hm]
    simp only [nullSet,indicator,mem_setOf_eq]
  have hi : Tendsto (fun n => ∫ a, (R n a)^2) atTop (𝓝 (∫ _ : ι → ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun a => (g.amp a)^2)
      (fun n => (Lp.memLp (R n)).integrable_sq.aestronglyMeasurable)
      (Lp.memLp g.amp).integrable_sq ?_ ?_
    · intro n
      filter_upwards [hh] with a ha
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ha.1 n]
      split
      · next h => rw [h,ratio_zero (mesh_pos n) ha.2.2,sub_self]; simp [sq_nonneg]
      · rw [sub_zero]
        exact pow_le_pow_left₀ (ratio_nonneg (mesh_pos n))
          (ratio_bound (mesh_pos n) ha.2.1 ha.2.2) _
    filter_upwards [hh] with a ha
    suffices Tendsto (fun n => R n a) atTop (𝓝 0) by simpa using this.pow 2
    by_cases hz : f.amp a = 0
    · simp [ha.1,hz,ratio_zero (mesh_pos _) ha.2.2]
    have hlim : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (show Tendsto
      (fun n => mesh n*(g.amp a)^2/(f.amp a)) atTop (𝓝 0) from
        by simpa using (hlim.mul_const ((g.amp a)^2)).div_const (f.amp a))
    · rw [ha.1 n,if_neg hz,sub_zero]
      exact ratio_nonneg (mesh_pos _)
    · rw [ha.1 n,if_neg hz,sub_zero]
      exact ratio_small (mesh_pos _) (lt_of_le_of_ne ha.2.1 (Ne.symm hz))
  rw [integral_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := hi.sqrt
  simp only [← norm_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at he
  exact he


theorem cut_move (hv : ∀ i, 0 < v i) (hf : Lowest v f) (g : Trial G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ι → ℝ, 0 ≤ u →
       ‖ahead u (zeroCut f g)-zeroCut f g‖ ≤ ‖u‖*C := by
  obtain ⟨C,hC,he⟩ := change_move hv hf g
  refine ⟨C,hC,fun u hu => ?_⟩
  have ht := zeroCut_limit f g
  exact le_of_tendsto ((((ahead u).continuous.tendsto _).comp ht).sub ht).norm
    (Eventually.of_forall fun n => he (mesh n) (mesh_pos n) u hu)

end RenewableSelfRevision.Ground
