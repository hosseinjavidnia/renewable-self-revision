import RenewableSelfRevision.Predictor.Probe
import RenewableSelfRevision.Predictor.Virtual

noncomputable section
namespace RenewableSelfRevision.Predictor
open RenewableSelfRevision.Learning MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal Classical

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}

def mistake (n d : ℝ) := 4*exp (-(n*d^2/2))

theorem ordering {p q l u r s : ℝ} (h : r+s < q-p) (hl : |l-p| ≤ r) (hu : |u-q| ≤ s) :
    l < u := by
  linarith [(abs_le.mp hl).2,(abs_le.mp hu).1]

variable [IsProbabilityMeasure μ]

structure Training (μ : Measure Ω) (F : Filtration ℕ m) where
  low : Assay μ F
  high : Assay μ F
  n : ℕ
  p : ℝ
  q : ℝ
  A : Set Ω
  l : Ω → ℕ
  u : Ω → ℕ
  hn : 0 < n
  sep : p < q
  completed : ∀ ω ∈ A, count low (l ω) ω = n ∧ count high (u ω) ω = n ∧
    average low (l ω) ω = p ∧ average high (u ω) ω = q

variable (T : Training μ F)

def Training.right :=
  {ω | empirical T.low (T.l ω) ω < empirical T.high (T.u ω) ω}

theorem Training.misorder :
    μ.real (T.A ∩ T.rightᶜ) ≤ mistake T.n (T.q-T.p) := by
  let r := (T.q-T.p)/2
  have hn : (0:ℝ) < T.n := by exact_mod_cast T.hn
  have hr : 0 ≤ r := by unfold r;linarith [T.sep]
  have h : T.A ∩ T.rightᶜ ⊆ miss T.low T.n r ∪ miss T.high T.n r := by
    rintro ω ⟨ha,hω⟩
    obtain ⟨hl,hu,hl',hu'⟩ := T.completed ω ha
    by_contra he
    have hh : |empirical T.low (T.l ω) ω-T.p| < r := by
      rw [←hl']
      exact lt_of_not_ge (fun hh => he (Or.inl ⟨_,hl,hh⟩))
    have hj : |empirical T.high (T.u ω) ω-T.q| < r := by
      rw [←hu']
      exact lt_of_not_ge (fun hh => he (Or.inr ⟨_,hu,hh⟩))
    apply hω
    unfold right
    simp only [mem_setOf_eq]
    unfold r at hh hj
    linarith [(abs_lt.mp hh).2,(abs_lt.mp hj).1]
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans
    ((add_le_add (miss_bound T.low hn hr) (miss_bound T.high hn hr)).trans_eq ?_))
  rw [mistake,exp_neg,show 2*T.n*r^2=(T.n*(T.q-T.p)^2/2) by unfold r;ring]
  ring

theorem Training.acquired :
    max 0 (μ.real T.A - mistake T.n (T.q-T.p)) ≤ μ.real (T.A ∩ T.right) :=
  first_passage T.misorder (fun _ ha he => ⟨ha,by_contra fun h => he ⟨ha,h⟩⟩)

theorem Training.renew {S : Type} [Fintype S] {ν : S → ℝ} {K A : Matrix S S ℝ}
    (G : Set S) {p : ℝ} (hν : Law ν) (ha : Subkernel A) (hk : Subkernel K)
    (hr : renews K G p) (hp : 0 ≤ p) (n : ℕ)
    (h : μ.real (T.A ∩ T.right) = ∑ i, G.indicator (Matrix.vecMul ν A) i) :
    max 0 (μ.real T.A - mistake T.n (T.q-T.p)) * p^n ≤ alive ν (A*K^n) :=
  (mul_le_mul_of_nonneg_right (T.acquired.trans_eq h) (by positivity)).trans
    (acquisition_lower hν ha hk hr n)

theorem selection_gap {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    s-s < s*(1-s) := by
  rw [sub_self]
  exact mul_pos hs.1 (sub_pos.mpr hs.2)


theorem mistake_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => mistake n d) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)*(d^2/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  simpa only [mistake,Function.comp_def,mul_div_assoc,mul_zero] using
    (tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul 4

theorem repayment {q p A δ M c w : ℝ} (hp : 0 ≤ p) (hq : p < q) (ha : δ < A)
    (hc : c < w) :
    ∀ᶠ n : ℕ in atTop, p^n < max 0 (A-δ)*q^n ∧ M + n*c < n*w := by
  have hq' := hp.trans_lt hq
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp hq'.le)
    ((div_lt_one hq').mpr hq)
  have he : Tendsto (fun n : ℕ => (n:ℝ)*(w-c)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hc)
  filter_upwards [hh.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    he.eventually (eventually_gt_atTop M)] with n hn hm
  constructor
  · rw [div_pow,div_lt_iff₀ (by positivity)] at hn
    rw [max_eq_right (sub_pos.mpr ha).le]
    exact hn
  linarith

theorem retry_delay {B start n : ℕ} (h : start ≤ B) :
    start+n+n ≤ B+2*n := by omega

theorem stream_delay {A B : ℕ → Prop} (ha : Monotone A) (hb : Monotone B)
    {a b : ℕ} (ha' : A a) (hb' : B b) (la : ∀ i, A i → a ≤ i) (lb : ∀ i, B i → b ≤ i) :
    A (max a b) ∧ B (max a b) ∧ ∀ i, A i ∧ B i → max a b ≤ i :=
  ⟨ha (le_max_left ..) ha',hb (le_max_right ..) hb',
    fun i hi => max_le (la i hi.1) (lb i hi.2)⟩

theorem missing_stream {A B : ℕ → Prop} (h : ∀ i, ¬A i) :
    ¬∃ i, A i ∧ B i := fun ⟨i,hi,_⟩ => h i hi

theorem long_run (n : ℕ) : 0 < ((1:ℝ)/2)^n := by positivity

end RenewableSelfRevision.Predictor
