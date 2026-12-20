import RenewableSelfRevision.JointLearning.Episode
import RenewableSelfRevision.Predictor.Poisson

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor
variable {a h d t e x y b c p : ℝ}

theorem one_extra (ha : 0 ≤ a) (hd : 0 ≤ d)  :
    poisson (a*d) 1 * poisson (a*(t-d)) 0 = a*d*exp (-(a*t)) ∧
    (∫ s in (0:ℝ)..d, a*exp (-(a*s))*exp (-(a*(t-s)))) = a*d*exp (-(a*t)) ∧
    0 ≤ poisson (a*d) 2 := by
  refine ⟨?_,?_,poisson_nn (mul_nonneg ha hd) _⟩
  · simp [poisson,mul_comm (exp (-(a*d))) (a*d)]
    rw [mul_assoc,←exp_add]
    ring_nf
  have he (s : ℝ) : a*exp (-(a*s))*exp (-(a*(t-s))) = a*exp (-(a*t)) := by
    rw [mul_assoc,←exp_add]
    ring_nf
  simp_rw [he]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem two_extra (ha : 0 < a) (hd : 0 < d) : 0 < poisson (a*d) 2 := by
  unfold poisson
  positivity

theorem ring_error (hd : 0 ≤ d) : 1-exp (-d) ∈ Set.Icc 0 d :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd)),by linarith [add_one_le_exp (-d)]⟩

theorem coupled (hd : 0 ≤ d) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |exp (-d)*x + (1-exp (-d))*y - x| ≤ 1-exp (-d) := by
  rw [show exp (-d)*x + (1-exp (-d))*y - x = (1-exp (-d))*(y-x) by ring,
    abs_mul,abs_of_nonneg (ring_error hd).1]
  exact mul_le_of_le_one_right (ring_error hd).1
    (abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩)

theorem signed_coupled (hd : 0 ≤ d) (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |exp (-d)*x + (1-exp (-d))*y - x| ≤ 2*e*d := by
  rw [show exp (-d)*x + (1-exp (-d))*y - x = (y-x)*(1-exp (-d)) by ring,
    abs_mul,abs_of_nonneg (ring_error hd).1,two_mul]
  exact mul_le_mul ((abs_sub ..).trans (add_le_add hy hx))
    (ring_error hd).2 (ring_error hd).1 (add_nonneg ((abs_nonneg _).trans hx)
      ((abs_nonneg _).trans hx))

def extra (h d : ℝ) := (1-exp (-d))/(exp (-d)*h + (1-exp (-d)))

theorem posterior_extra (hh : 0 < h) (hd : 0 ≤ d) (he : e ∈ Set.Icc 0 (1-exp (-d))) :
    e/(exp (-d)*h + e) ≤ extra h d := by
  unfold extra
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (by positivity) he.1)
    (add_pos_of_pos_of_nonneg (by positivity) (ring_error hd).1)]
  linarith [mul_le_mul_of_nonneg_left he.2 (mul_pos (exp_pos (-d)) hh).le]

theorem conditional_error (hh : 0 < h) (hd : 0 ≤ d) (he : e ∈ Set.Icc 0 (1-exp (-d)))
    (hb : b ∈ Set.Icc 0 1) (hx : x ≤ b*h) (hy : y ≤ e) :
    (exp (-d)*x + y)/(exp (-d)*h + e) ≤ (1-extra h d)*b + extra h d := by
  have hp := posterior_extra hh hd he
  let w := exp (-d)*h + e
  have hw : 0 < w := add_pos_of_pos_of_nonneg (by positivity) he.1
  refine le_trans (b:=(1-e/w)*b + e/w) ?_ ?_
  · rw [div_le_iff₀ hw]
    have hi : ((1-e/w)*b + e/w)*w = b*(w-e)+e := by field_simp
    rw [hi]
    unfold w
    linarith [mul_le_mul_of_nonneg_left hx (exp_pos (-d)).le]
  change e/w ≤ _ at hp
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hb.2)]

theorem persists {I : Type*} [Finite I] {h t b c : I → ℝ}
    (hh : ∀ i, 0 < h i) (hb : ∀ i, b i < c i) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ i,
      (1-extra (h i) (a*t i))*b i + extra (h i) (a*t i) < c i := by
  apply Filter.eventually_all.mpr
  intro i
  have hv : ContinuousAt (fun a => (1-extra (h i) (a*t i))*b i + extra (h i) (a*t i)) 0 := by
    unfold extra
    fun_prop (disch:=simp [(hh i).ne'])
  exact hv.eventually_lt continuousAt_const (by simpa [extra] using hb i)



open MeasureTheory

theorem interruption {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (miss : Fin N → Set Ω) (E : Set Ω)
    (he : μ.real E ≤ a) (hm : ∀ i, μ.real (miss i) ≤ 1/(4*N)) :
    1-a-1/4 ≤ μ.real (E ∪ ⋃ i, miss i)ᶜ := by
    have hu := (measureReal_union_le (μ:=μ) E (⋃ i, miss i)).trans (add_le_add he
      ((measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun i _ => hm i))))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,show (N:ℝ)*(1/(4*N)) = 1/4
      by field_simp] at hu
    have hh := measureReal_union_le (μ:=μ) (E ∪ ⋃ i, miss i) (E ∪ ⋃ i, miss i)ᶜ
    rw [Set.union_compl_self,measureReal_univ_eq_one] at hh
    linarith

theorem no_uniform_cap {C δ α : ℝ} (hc : 0 < C) (hd : 0 < d) (he : 0 < e)
    (hδ : 0 < δ) (ha : α < 1/2) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Set.Icc (0:ℝ) (C*n),
      let a := 1/(n:ℝ)^2
      0 < a ∧
      32/(3*δ^2)*(log (2/α)+log (1/(Response.Assay.half τ).real (Response.Assay.band δ))) ≤ n ∧
      exp (-(n*δ^2/8)) < (a*d*exp (-(a*D)))*e*(1-α-1/4) := by
  have hh : 0 < 1-α-1/4 := by linarith
  let c := d*exp (-C)*e*(1-α-1/4)
  have hc' : 0 < c := by unfold c;positivity
  have hv := (summable_pow_mul_exp_neg_nat_mul 2 (show 0 < δ^2/8 by positivity)
    ).tendsto_atTop_zero
  let m := 32/(3*δ^2)*(log (2/α)+
    log (1/(Response.Assay.half τ).real (Response.Assay.band δ)))
  filter_upwards [hv.eventually (gt_mem_nhds hc'),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop m)] with n hn hn' hm
  intro D hD
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨by positivity,hm,?_⟩
  have hz : (1/(n:ℝ)^2)*D ≤ C := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact hD.2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
  have hi := exp_le_exp.mpr (neg_le_neg hz)
  refine lt_of_lt_of_le (b:=1/(n:ℝ)^2*d*exp (-C)*e*(1-α-1/4)) ?_ (by gcongr)
  rw [show -(n*δ^2/8) = -(δ^2/8)*(n:ℝ) by ring,show
    1/(n:ℝ)^2*d*exp (-C)*e*(1-α-1/4) = c/(n:ℝ)^2 by unfold c;ring]
  rw [lt_div_iff₀ (by positivity),mul_comm]
  exact hn


end RenewableSelfRevision.JointLearning
