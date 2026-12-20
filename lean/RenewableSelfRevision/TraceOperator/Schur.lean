import RenewableSelfRevision.TraceOperator.Mass
import RenewableSelfRevision.TraceOperator.Power

noncomputable section
namespace RenewableSelfRevision.TraceOperator
open RenewableSelfRevision.Energy RenewableSelfRevision.TraceWalk Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

section Symmetry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : H →L[ℝ] H) (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hp : ∀ x, 0 ≤ ⟪A x,x⟫)

include hA hp

theorem positive_power (n : ℕ) (x : H) : 0 ≤ ⟪(A^n) x,x⟫ := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [pow_add,ContinuousLinearMap.mul_apply,symmetric_power A hA,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [two_mul,add_assoc,pow_add,ContinuousLinearMap.mul_apply,symmetric_power A hA,
    pow_succ',ContinuousLinearMap.mul_apply]
  exact hp _

theorem no_excess_growth {x : H} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ‖(A^n) x‖ ≤ M^n * C) : ‖A x‖ ≤ M * ‖x‖ := by
  by_cases hx : A x = 0
  · rw [hx,norm_zero]; exact mul_nonneg hM (norm_nonneg _)
  have hy := norm_pos_iff.mpr hx
  suffices quotient A (A x) ≤ M from
    (quotient_above A hA hp x).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  by_contra! hq
  have hq' := hM.trans_lt hq
  have hm : 0 < M*C+1 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hy hm) ((div_lt_one hq').mpr hq)
  rw [div_pow,div_lt_div_iff₀ (by positivity) hm] at hn
  have hu := (orbit_sandwich A hA hp n (A x)).1
  rw [← ContinuousLinearMap.mul_apply,← pow_succ] at hu
  have hh := hu.trans (h (n+1))
  rw [pow_succ] at hh
  linarith [pow_nonneg hM n]

end Symmetry

variable {ι : Type*} [Fintype ι]

theorem smul_order {x y : Space ι} {c : ℝ} (hc : 0 ≤ c) (h : x ≤ y) :
    c • x ≤ c • y := by
  rw [← sub_nonneg,← smul_sub]
  exact smul_nn hc (sub_nonneg.mpr h)

theorem power_order (A : Space ι →L[ℝ] Space ι) (hm : Monotone A) (n : ℕ) :
    Monotone (A^n : Space ι →L[ℝ] Space ι) := by
  induction n with
  | zero => intro f g h; simpa
  | succ n ih =>
    intro f g h
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    exact hm (ih h)

theorem map_abs (A : Space ι →L[ℝ] Space ι) (hm : Monotone A) (f : Space ι) :
    |A f| ≤ A |f| := by
  change A f ⊔ -(A f) ≤ _
  rw [← map_neg]
  exact sup_le (hm le_sup_left) (hm le_sup_right)

theorem schur_orbit (A : Space ι →L[ℝ] Space ι) (hm : Monotone A)
    {g f : Space ι} {M : ℝ} (hM : 0 ≤ M) (hg : A g ≤ M • g)
    (hf : |f| ≤ g) (n : ℕ) : |(A^n) f| ≤ M^n • g := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ,← smul_smul]
    refine (map_abs A hm _).trans ((hm ih).trans ?_)
    rw [map_smul]
    exact smul_order (pow_nonneg hM n) hg

theorem schur_bounded (A : Space ι →L[ℝ] Space ι)
    (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hp : ∀ x, 0 ≤ ⟪A x,x⟫) (hm : Monotone A)
    {g f : Space ι} {M c : ℝ} (hM : 0 ≤ M) (hg : A g ≤ M • g)
    (hc : 0 ≤ c) (hf : |f| ≤ c • g) : ‖A f‖ ≤ M * ‖f‖ := by
  apply no_excess_growth A hA hp hM (norm_nonneg (c • g))
  intro n
  have hg' : A (c • g) ≤ M • (c • g) := by
    rw [map_smul,smul_comm M]
    exact smul_order hc hg
  have hh := norm_le_norm_of_abs_le_abs ((schur_orbit A hm hM hg' hf n).trans (le_abs_self _))
  rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hM n)] at hh



def truncSet (g f : Space ι) (n : ℕ) := {x : ι → ℝ | |f x| ≤ (n:ℝ)*g x}

theorem trunc_meas (g f : Space ι) (n : ℕ) : MeasurableSet (truncSet g f n) :=
  measurableSet_le (continuous_abs.measurable.comp (Lp.stronglyMeasurable f).measurable)
    (measurable_const.mul (Lp.stronglyMeasurable g).measurable)

def truncated (g f : Space ι) (n : ℕ) := mask (trunc_meas g f n) f

theorem truncated_le (g f : Space ι) (hg : 0 ≤ g) (n : ℕ) :
    |truncated g f n| ≤ (n:ℝ) • g := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul (n:ℝ) g, Lp.coeFn_abs (truncated g f n),
      mask_ae (trunc_meas g f n) f,(Lp.coeFn_nonneg _).mpr hg] with x hn ha hf hg'
  rw [ha,truncated,hf,hn,Pi.smul_apply,smul_eq_mul]
  by_cases h : x ∈ truncSet g f n
  · rw [indicator_of_mem h]; exact h
  rw [indicator_of_notMem h,abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hg'

theorem truncated_limit (g f : Space ι) (h : ∀ᵐ x ∂volume, 0 < g x ∨ f x = 0) :
    Tendsto (truncated g f) atTop (𝓝 f) := by
  let R := fun n x => ((truncSet g f n)ᶜ).indicator (fun y => (f y)^2) x
  have hh : Tendsto (fun n => ∫ x, R n x) atTop (𝓝 (∫ _ : ι → ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (f x)^2) (fun n =>
      ((Lp.stronglyMeasurable f).pow 2).aestronglyMeasurable.indicator (trunc_meas g f n).compl)
      (Lp.memLp f).integrable_sq ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ truncSet g f n
      · simp [R,hx,sq_nonneg]
      simp [R,hx,Real.norm_eq_abs]
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx with hx|hx
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (|f x| / g x))] with n hn
      have ht : x ∈ truncSet g f n := (div_le_iff₀ hx).mp hn
      simp [R,ht]
    exact Eventually.of_forall fun n => by simp [R,indicator,hx]
  rw [integral_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Tendsto.congr' ?_ (show Tendsto (fun n => Real.sqrt (∫ x, R n x)) atTop (𝓝 0) from
    by simpa using hh.sqrt)
  refine Eventually.of_forall fun n => ?_
  have hsub : truncated g f n - f = -mask (trunc_meas g f n).compl f := by
    rw [← neg_sub,neg_inj]
    exact sub_eq_of_eq_add' (split_mask (trunc_meas g f n) f).symm
  dsimp only
  rw [hsub,norm_neg]
  simp only [R,integral_indicator (trunc_meas g f n).compl]
  rw [← mask_sq (trunc_meas g f n).compl,Real.sqrt_sq (norm_nonneg _)]

theorem schur_supported (A : Space ι →L[ℝ] Space ι)
    (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hp : ∀ x, 0 ≤ ⟪A x,x⟫) (hm : Monotone A)
    {g f : Space ι} {M : ℝ} (hM : 0 ≤ M) (hg : A g ≤ M • g)
    (hn : 0 ≤ g) (hf : ∀ᵐ x ∂volume, 0 < g x ∨ f x = 0) : ‖A f‖ ≤ M * ‖f‖ := by
  have ht := truncated_limit g f hf
  exact le_of_tendsto_of_tendsto ((A.continuous.tendsto f).comp ht).norm (ht.norm.const_mul M)
    (Eventually.of_forall fun n => schur_bounded A hA hp hm hM hg (Nat.cast_nonneg n)
      (truncated_le g f hn n))





variable (v m : ι → ℝ) {G : Set (ι → ℝ)} (hK : IsCompact G) {B : ℝ}

theorem mass_nn (hv : ∀ i, 0 < v i) (n : ℕ) (x : ι → ℝ) :
    0 ≤ mass v m G B n x := by
  induction n generalizing x with
  | zero => rw [mass]; split <;> norm_num
  | succ n ih =>
    rw [mass]
    split
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ (ih _)
      cases a with
      | none => exact mul_nonneg (holding_nn v hv) zero_le_one
      | some a =>
        have hc := clock_pos v hv
        rcases a with ⟨i,_|_⟩ <;> exact mul_nonneg
          (div_nonneg (hv i).le (by positivity : 0 ≤ 2*clock v)) (Real.exp_pos _).le
    exact le_rfl

theorem ground_bound (hB : 0 < B) (hQ : G ⊆ quadrant ι) (n : ℕ) {M : ℝ}
    (hM : ∀ x, mass v m G B n x ≤ M) :
    (step v m hK.measurableSet B ^ n) (ground v m hK) ≤ M • ground v m hK := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [mass_power v m hK hB hQ n, ground_ae v m hK,
    Lp.coeFn_smul M (ground v m hK)] with x he hg hh
  rw [he,hh,Pi.smul_apply,hg,smul_eq_mul]
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x) (weight_pos v m x).le
  rw [indicator_of_notMem hx,mass_out _ _ _ _ hx,mul_zero,mul_zero]

theorem norm_mass (hB : 0 < B) (hv : ∀ i, 0 < v i)
    (hQ : G ⊆ quadrant ι) {f : Space ι} (hf : supported G f)
    (n : ℕ) {M : ℝ} (hM : ∀ x, mass v m G B n x ≤ M) :
    ‖(step v m hK.measurableSet B ^ n) f‖ ≤ M * ‖f‖ := by
  have hs := symmetric_step v m hK.measurableSet B
  refine schur_supported _ (symmetric_power _ hs n)
    (positive_power _ hs (positive_step v m hK.measurableSet B hv) n)
    (power_order _ (monotone_step v m hK.measurableSet B hv) n)
    ((mass_nn v m hv n 0).trans (hM 0)) (ground_bound v m hK hB hQ n hM)
    (ground_nn v m hK) ?_
  filter_upwards [ground_ae v m hK,hf] with x hx h'
  by_cases hh : x ∈ G
  · rw [hx,indicator_of_mem hh]; exact Or.inl (weight_pos v m x)
  exact Or.inr (h' hh)

theorem op_norm_mass (hB : 0 < B) (hv : ∀ i, 0 < v i) (hQ : G ⊆ quadrant ι)
    {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : ∀ x, mass v m G B n x ≤ M) :
    ‖step v m hK.measurableSet B ^ n‖ ≤ M := by
  have hm := (mass_nn v m hv n 0).trans (hM 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro f
  have he : (step v m hK.measurableSet B ^ n) f =
      (step v m hK.measurableSet B ^ n) (mask hK.measurableSet f) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,step_apply,
      step_apply,(mask_iff _ _).mpr (supported_mask hK.measurableSet f)]
  rw [he]
  exact (norm_mass v m hK hB hv hQ (supported_mask _ _) n hM).trans
    (mul_le_mul_of_nonneg_left (mask_norm _ _) hm)

theorem mass_bound (hB : 0 < B) (hv : ∀ i, 0 < v i) (hQ : G ⊆ quadrant ι)
    {f : Space ι} (hf : supported G f) (hnorm : ‖f‖ = 1)
    (n : ℕ) (hM : ∀ x, mass v m G B n x ≤ mass v m G B n 0) :
    ⟪step v m hK.measurableSet B f,f⟫^n ≤ mass v m G B n 0 := by
  have he := (orbit_sandwich _ (symmetric_step v m hK.measurableSet B)
    (positive_step v m hK.measurableSet B hv) n f).1
  simpa only [quotient,hnorm,mul_one,one_pow,div_one] using
    he.trans (norm_mass v m hK hB hv hQ hf n hM)


end RenewableSelfRevision.TraceOperator
