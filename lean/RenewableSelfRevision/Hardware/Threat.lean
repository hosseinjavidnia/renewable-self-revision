import RenewableSelfRevision.Hardware.Trial
import RenewableSelfRevision.Response.Cue
import RenewableSelfRevision.Hardware.Measured

open Set Real MeasureTheory ProbabilityTheory Filter Topology
open RenewableSelfRevision.Learning RenewableSelfRevision.Formation RenewableSelfRevision.Response
noncomputable section
namespace RenewableSelfRevision.Hardware.Threat

def flip (b : Bool) : ℝ := if b then 0.35 else 0.005

def risk (i : Plant) (R p : ℝ) :=
  match i with
  | .catalyst => 1-R*((1-p)*race 5+p*race 3)
  | .exchange => 1-R*((1-p)*0.95+p*0.05)

theorem response (i : Plant) {R : ℝ} (h : R ∈ Icc (0.998:ℝ) 1) :
    let high := risk i R (flip true)
    let low := risk i R (flip false)
    (match i with | .catalyst => 0.027 | .exchange => 0.30) < high-low ∧
      0.185+0.004 < high ∧ low < 0.185-0.004 := by
  obtain ⟨hl,hu⟩ := h
  cases i with
  | exchange =>
    simp only [risk,flip,if_true,Bool.false_eq_true,if_false]
    constructor <;> [linarith; constructor <;> linarith]
  | catalyst =>
    have h5 := race_bounds (j:=5) (by norm_num)
    have h3 := race_bounds (j:=3) (by norm_num)
    have h5l := mul_le_mul hl h5.1.le (by norm_num) (by linarith)
    have h5u := mul_le_mul hu h5.2.le (by linarith [h5.1]) zero_le_one
    have h3l := mul_le_mul hl h3.1.le (by norm_num) (by linarith)
    have h3u := mul_le_mul hu h3.2.le (by linarith [h3.1]) zero_le_one
    simp only [risk,flip,if_true,Bool.false_eq_true,if_false]
    constructor <;> [linarith; constructor <;> linarith]

theorem detect {J : Type*} (i : Plant) {R : ℝ} (h : R ∈ Icc (0.998:ℝ) 1)
    (j : J) (p u : J × Bool → ℝ)
    (hp : ∀ b, p (j,b) = risk i R (flip b))
    (hn : ∀ k, k ≠ j → p (k,true) = p (k,false))
    (hu : ∀ k, |u k-p k| ≤ 0.002) :
    (∀ k, 0 < Response.contrast u 0.002 k ↔ k = j) ∧
    ∀ b, 0.185 < u (j,b)-0.002 ↔ b = true := by
  obtain ⟨he,h1,h0⟩ := response i h
  refine ⟨signal_exact j hu ?_ hn,?_⟩
  · rw [hp,hp]
    cases i <;> norm_num at he <;> linarith
  intro b
  have hh := abs_le.mp (hu (j,b))
  rw [hp] at hh
  cases b <;> simp only [Bool.false_eq_true,iff_false,iff_true] <;> linarith [hh.1,hh.2]

theorem odds {ε p N D : ℝ} (he : ε ∈ Icc (0:ℝ) 0.000001)
    (hp : p ∈ Icc (0.005:ℝ) 1) (hn : N ≤ (1-p)*ε)
    (hl : p*(1-ε) ≤ D) :
    0.004 < D ∧ N/D ≤ (1-p)*ε/(p*(1-ε)) ∧ N/D < 0.00021 := by
  obtain ⟨h0,h1⟩ := he
  obtain ⟨h2,h3⟩ := hp
  have ha := mul_le_mul h2 (show 0.999999 ≤ 1-ε by linarith) (by norm_num) (by linarith)
  have he' : 0 < p*(1-ε) := by linarith
  have hh := div_le_div₀ (mul_nonneg (sub_nonneg.mpr h3) h0) hn he' hl
  refine ⟨by linarith,hh,hh.trans_lt ((div_lt_iff₀ he').mpr ?_)⟩
  linarith [mul_nonneg (show 0 ≤ p by linarith) h0]

theorem mass {p ε : ℝ} (he : ε ≤ 0.000001) (hp : 0.005 ≤ p) :
    0.004 < p*0.84*(1-ε) ∧ (0.35 ≤ p → 0.25 < p*0.84*(1-ε)) := by
  constructor
  · linarith [mul_le_mul hp (show 0.999999 ≤ 1-ε by linarith) (by norm_num) (by linarith)]
  intro h
  linarith [mul_le_mul h (show 0.999999 ≤ 1-ε by linarith) (by norm_num) (by linarith)]

theorem prior {p ε : ℝ} (he : ε ∈ Icc (0:ℝ) 0.000001) (hp : p ∈ Icc (0.35:ℝ) 1) :
    (1-p)*ε/(p*(1-ε)) ≤ 0.65*ε/(0.35*(1-ε)) ∧
    0.65*ε/(0.35*(1-ε)) < 0.000004 := by
  obtain ⟨h0,h1⟩ := he
  have h2 := hp.1
  have h3 : 0 < 1-ε := by linarith
  refine ⟨div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) h0) (by positivity)
    (mul_le_mul_of_nonneg_right h2 h3.le), (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith


variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}

/-- Use signed encoding 2X−1 of the frequency indicators. No common
positive lower frequency limit is needed across different designs. -/
theorem rare (T : Trials μ F) (n k : ℕ) {f : ℝ} (hn : 0 < n) (hf : k < n*f)
    (h : ∀ i < n, ∀ ω, T.keep i ω = 1 ∧ 2*f-1 ≤ T.mean i ω) :
    μ.real {ω | (∑ i ∈ Finset.range n, (T.mark i ω+1)/2) < k} ≤
      exp (-(2*n*(f-k/n)^2)) := by
  let d := f-k/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ hn').mpr (by linarith))
  rw [exp_neg,←one_div]
  refine (measureReal_mono ?_).trans (trial_crossing T (-(2*d)) (exp_pos _))
  intro ω hω
  refine ⟨n,?_⟩
  have hh (i : ℕ) (hi : i ∈ Finset.range n) := h i (Finset.mem_range.mp hi) ω
  have hm : retained T n ω = n := by
    unfold retained
    rw [Finset.sum_congr rfl fun i hi => (hh i hi).1]
    simp
  have he : centeredScore T n ω ≤ -(2*n*d) := by
    have hu := Finset.sum_le_sum (s:=Finset.range n) (fun i hi => (hh i hi).2)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hu
    change (∑ i ∈ Finset.range n, (T.mark i ω+1)/2) < k at hω
    rw [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] at hω
    have hk (i) (hi : i ∈ Finset.range n) : increment T i ω = T.mark i ω-T.mean i ω :=
      by rw [increment,(hh i hi).1,one_mul]
    rw [centeredScore,Finset.sum_congr rfl hk,Finset.sum_sub_distrib,
      show 2*n*d = 2*(n*f-k) by unfold d;field_simp]
    linarith
  rw [capital,hm,exp_le_exp]
  change 2*n*d^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left he hd.le]

theorem finite_counts {f ε : ℝ} (hf : 0 < f) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k < n*f ∧ exp (-(2*n*(f-k/n)^2)) < ε := by
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hf
  have he' := ((tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < 2*(f/2)^2 by positivity)))).eventually
      (gt_mem_nhds he)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*k:ℝ)), he',eventually_gt_atTop 0]
    with n hk hε hn
  have hh : (k:ℝ)/n < f/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨by linarith,lt_of_le_of_lt (exp_le_exp.mpr (neg_le_neg ?_)) hε⟩
  dsimp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ f/2 by positivity)
    (show f/2 ≤ f-k/n by linarith) 2) (Nat.cast_nonneg (α:=ℝ) n)]

end RenewableSelfRevision.Hardware.Threat
