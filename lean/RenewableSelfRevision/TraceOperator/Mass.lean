import RenewableSelfRevision.TraceOperator.Rayleigh

noncomputable section
namespace RenewableSelfRevision.TraceOperator
open RenewableSelfRevision.Energy RenewableSelfRevision.TraceWalk Set MeasureTheory Filter
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) {G : Set (ι → ℝ)}
  (hG : MeasurableSet G) (B : ℝ)

def weight (x : ι → ℝ) := Real.exp (∑ i, (m i/v i)*x i)

theorem weight_pos (x : ι → ℝ) : 0 < weight v m x := Real.exp_pos _

theorem weight_shift (x : ι → ℝ) (i : ι) (t : ℝ) :
    weight v m (x+Pi.single i t) = weight v m x * Real.exp ((m i/v i)*t) := by
  simp only [weight,Pi.add_apply,mul_add,Finset.sum_add_distrib,Real.exp_add]
  have h : ∑ j, m j/v j * (Pi.single i t : ι → ℝ) j = m i/v i*t := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h]

theorem weight_back (x : ι → ℝ) (i : ι) (t : ℝ) :
    weight v m (x+-Pi.single i t) = weight v m x * Real.exp (-(m i/v i)*t) := by
  rw [← Pi.single_neg,weight_shift,mul_neg,neg_mul]

variable (hK : IsCompact G)

include hK in
theorem weight_lp : MemLp (G.indicator (weight v m)) 2 volume := by
  have hc : Continuous (weight v m) := by unfold weight; fun_prop
  rw [memLp_indicator_iff_restrict hK.measurableSet,
    memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  exact ((hc.pow 2).continuousOn).integrableOn_compact hK

def ground : Space ι := (weight_lp v m hK).toLp _

theorem ground_ae : ⇑(ground v m hK) =ᵐ[volume] G.indicator (weight v m) :=
  (weight_lp v m hK).coeFn_toLp

theorem ground_nn : 0 ≤ ground v m hK := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [ground_ae v m hK] with x hx
  by_cases h : x ∈ G
  · rw [hx,indicator_of_mem h]; exact (weight_pos v m x).le
  rw [hx,indicator_of_notMem h]
  exact le_rfl

theorem coe_sum (P : ι → Space ι) (s : Finset ι) :
    ⇑(∑ i ∈ s, P i) =ᵐ[volume] fun x => ∑ i ∈ s, P i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (P i) (∑ j ∈ s,P j)] with x hx h'
    rw [h',Pi.add_apply,hx,Finset.sum_insert hi]

theorem pair_ae (i : ι) (f : Space ι) :
    ⇑(reflectedPair v m B i f) =ᵐ[volume] fun x =>
      f (x+Pi.single i B⁻¹) + f (x+-Pi.single i B⁻¹) +
      Real.exp (-(m i/v i)*B⁻¹) * (wall i B⁻¹).indicator f x := by
  let a := (Pi.single i B⁻¹ : ι → ℝ)
  let t := Real.exp (-(m i/v i)*B⁻¹)
  rw [pair_apply]
  filter_upwards [Lp.coeFn_add (move a f + move (-a) f) (t • mask (wall_meas i B⁻¹) f),
    Lp.coeFn_add (move a f) (move (-a) f),move_ae a f,move_ae (-a) f,
    Lp.coeFn_smul t (mask (wall_meas i B⁻¹) f),mask_ae (wall_meas i B⁻¹) f] with x h h' ha hb ht hh
  simp only [a,t] at *
  rw [h,Pi.add_apply,h',Pi.add_apply,ha,hb,ht,Pi.smul_apply,hh,smul_eq_mul]

theorem raw_ae (f : Space ι) :
    ⇑(raw v m B f) =ᵐ[volume] fun x =>
      (1 - (∑ i, v i) / clock v) * f x +
      ∑ i, (v i / (2 * clock v)) * (reflectedPair v m B i f x) := by
  let P := fun i => (v i / (2 * clock v)) • reflectedPair v m B i f
  let t := (1 - (∑ i, v i) / clock v)
  have he : ∀ᵐ x ∂volume, ∀ i, P i x = v i / (2 * clock v) * reflectedPair v m B i f x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (v i / (2 * clock v)) _
  rw [raw_apply]
  filter_upwards [he,Lp.coeFn_add (t • f) (∑ i, P i),coe_sum P Finset.univ,
    Lp.coeFn_smul t f] with x h h' hs ht
  change ((t • f) + ∑ i,P i) x = _
  rw [h',Pi.add_apply,ht,hs]
  exact congrArg ((t*f x)+·) (Finset.sum_congr rfl fun i _ => h i)


theorem mass_out (n : ℕ) {x : ι → ℝ} (hx : x ∉ G) : mass v m G B n x = 0 := by
  cases n <;> rw [mass,if_neg hx]

theorem pair_conjugate {B : ℝ} (hB : 0 < B) (hQ : G ⊆ quadrant ι)
    (g : (ι → ℝ) → ℝ) (hg : ∀ x, x ∉ G → g x = 0)
    {f : Space ι} (h : ⇑f =ᵐ[volume] fun x => weight v m x * g x)
    (i : ι) :
    ∀ᵐ x ∂volume,
      reflectedPair v m B i f x = weight v m x * (
        tilt v m B (some (i,true)) * g (advance B x (some (i,true))) +
        tilt v m B (some (i,false)) * g (advance B x (some (i,false)))) := by
  filter_upwards [pair_ae v m B i f,h,ae_add (Pi.single i B⁻¹) h,
    ae_add (-(Pi.single i B⁻¹)) h] with x hp hx hup hdown
  rw [hp,hup,hdown,weight_shift,weight_back,tilt,tilt,advance,advance]
  by_cases hw : x i < B⁻¹
  · have hy : x + -Pi.single i B⁻¹ ∉ G := by
      intro hg
      exact (not_le_of_gt hw) ((axis_sub i (inv_pos.mpr hB).le x).mp (hQ hg)).2
    rw [indicator_of_mem (show x ∈ wall i B⁻¹ from hw),if_pos hw,hx,hg _ hy]
    ring
  rw [indicator_of_notMem (show x ∉ wall i B⁻¹ from hw),if_neg hw,sub_eq_add_neg]
  ring

theorem ae_step {B : ℝ} (hB : 0 < B) (hQ : G ⊆ quadrant ι)
    (g : (ι → ℝ) → ℝ) (hg : ∀ x, x ∉ G → g x = 0)
    {f : Space ι} (h : ⇑f =ᵐ[volume] fun x => weight v m x * g x) :
    ⇑(step v m hG B f) =ᵐ[volume] fun x => weight v m x * (if x ∈ G then ∑ a, prob v a * tilt v m B a * g (advance B x a) else 0) := by
  have hf : supported G f := by
    filter_upwards [h] with x hx
    exact fun hn => by rw [hx,hg _ hn,mul_zero]
  have he := ae_all_iff.mpr (pair_conjugate v m hB hQ g hg h)
  rw [step_apply,(mask_iff hG f).mpr hf]
  filter_upwards [h,mask_ae hG (raw v m B f),raw_ae v m B f,he] with x hx hm hr hh
  rw [hm]
  by_cases hg : x ∈ G
  · rw [indicator_of_mem hg,if_pos hg,hr,hx,Fintype.sum_option,Fintype.sum_prod_type,
      mul_add,Finset.mul_sum]
    congr 1
    · simp [prob,tilt,advance,mul_left_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hh i,Fintype.sum_bool,prob,prob]
    ring
  rw [indicator_of_notMem hg,if_neg hg,mul_zero]

theorem mass_power {B : ℝ} (hB : 0 < B) (hQ : G ⊆ quadrant ι) (n : ℕ) :
    ⇑(((step v m hK.measurableSet B)^n) (ground v m hK)) =ᵐ[volume]
       fun x => weight v m x * mass v m G B n x := by
  induction n with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply]
    filter_upwards [ground_ae v m hK] with x hx
    by_cases h : x ∈ G <;> simp [hx,h,mass]
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    simpa only [mass] using ae_step v m hK.measurableSet hB hQ (mass v m G B n)
      (fun _ hx => mass_out _ _ _ _ hx) ih


end RenewableSelfRevision.TraceOperator

