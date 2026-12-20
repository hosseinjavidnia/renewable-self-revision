import RenewableSelfRevision.Response.Confidence
import RenewableSelfRevision.Predictor.ShieldGate

noncomputable section
namespace RenewableSelfRevision.Response
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Predictor MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : Type*} [Fintype J] [Nonempty J] {F : Filtration ℕ m}

theorem count_signal {k t : ℝ} (X : Count μ (k*t)) :
    μ.real {ω | 1 ≤ X.n ω} = coupon t k := by
  rw [X.upper,coupon]
  simp [cdf,poisson]

omit [IsProbabilityMeasure μ] in
theorem independent_noise {A B : Set Ω} (hi : IndepSet A B μ) (ha : 0 < μ.real A) :
    μ.real (A ∩ B)/μ.real A = μ.real B := by
  rw [measureReal_def,hi.measure_inter_eq_mul,ENNReal.toReal_mul,←measureReal_def,←measureReal_def,
    mul_div_cancel_left₀ _ ha.ne']

theorem emission_only (a p : ℝ) :
    HasDerivAt (fun q : ℝ => (1-q)*a+q*a) 0 p := by
  rw [show (fun q : ℝ => (1-q)*a+q*a) = (fun _ => a) by ext;ring]
  exact hasDerivAt_const ..

def contrast (u : J × Bool → ℝ) (r : ℝ) (i : J) :=
  |u (i,true) - u (i,false)|-2*r

omit [Fintype J] [Nonempty J] in
theorem signal_exact {u p : J × Bool → ℝ} {r : ℝ} (j : J)
    (hu : ∀ i, |u i-p i| ≤ r) (hj : 4*r < p (j,true)-p (j,false))
    (hn : ∀ i, i ≠ j → p (i,true) = p (i,false)) (i : J) :
    0 < contrast u r i ↔ i = j := by
  have ha := abs_le.mp (hu (i,true))
  have hb := abs_le.mp (hu (i,false))
  unfold contrast
  constructor
  · intro hh
    by_contra he
    have hm : |u (i,true) - u (i,false)| ≤ 2*r :=
      abs_le.mpr ⟨by linarith [hn i he],by linarith [hn i he]⟩
    linarith
  rintro rfl
  linarith [le_abs_self (u (i,true)-u (i,false))]

def cueRadius (η : ℝ) (J n : ℕ) := sqrt (log (4*J/η)/(2*n))

theorem identify (T : J × Bool → Assay μ F) (p : J × Bool → ℝ) (j : J)
    {η : ℝ} (he : η ∈ Ioc (0:ℝ) 1) {n : ℕ} (hn : 0 < n)
    (hj : 4*cueRadius η (Fintype.card J) n < p (j,true)-p (j,false))
    (hnoise : ∀ i, i ≠ j → p (i,true) = p (i,false))
    (A : Set Ω) (k : J × Bool → Ω → ℕ)
    (h : ∀ ω ∈ A, ∀ i, count (T i) (k i ω) ω = n ∧ average (T i) (k i ω) ω = p i) :
    let right := {ω | ∀ i, 0 < contrast (fun x => empirical (T x) (k x ω) ω)
      (cueRadius η (Fintype.card J) n) i ↔ i = j}
    μ.real (A ∩ rightᶜ) ≤ η ∧ max 0 (μ.real A-η) ≤ μ.real (A ∩ right) := by
  intro right
  have hr : cueRadius η (Fintype.card J) n = fixedRadius η (Fintype.card (J × Bool)) n := by
    simp [cueRadius,fixedRadius]
    ring_nf
  have hall (ω : Ω) (ha : ω ∈ A) (ho : ω ∉ missFamily T η n) : ω ∈ right := by
    refine signal_exact j (fun i => ?_) hj hnoise
    rw [hr,← (h ω ha i).2]
    exact check_ok T ho i (h ω ha i).1
  have hh := finite_checks T he.1 he.2 (show (0:ℝ) < n by exact_mod_cast hn)
  refine ⟨(measureReal_mono ?_).trans hh,first_passage hh
    (fun ω ha ho => ⟨ha,hall ω ha ho⟩)⟩
  exact fun ω hw => by_contra fun ho => hw.2 (hall ω hw.1 ho)

def surprisal (x : ℝ) := -log x / log 2

theorem fair_bit : surprisal (1/2) = 1 := by
  rw [surprisal,one_div,log_inv,neg_neg,div_self (log_pos one_lt_two).ne']

theorem common_threat : Tendsto (fun ε : ℝ => surprisal (1-ε)) (𝓝[>] 0) (𝓝 0) := by
  have hh := ((((continuousAt_id (x:=(0:ℝ))).const_sub 1).log
    (show (1:ℝ)-0 ≠ 0 by norm_num)).neg.div_const (log 2)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  simpa [surprisal,id] using hh

end RenewableSelfRevision.Response

