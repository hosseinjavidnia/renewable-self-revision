import RenewableSelfRevision.JointLearning.Path
import RenewableSelfRevision.JointLearning.Coupling
import RenewableSelfRevision.Counting.Observed

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Counting RenewableSelfRevision.Renewal RenewableSelfRevision.Predictor MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
variable {U r a δ ζ t D d l₀ lmax c : ℝ} {L M : ℕ}

inductive PaidPath (U r a δ ζ : ℝ) : ℕ → ℕ → ℝ → ℝ → Prop
  | step {S : Type} [Fintype S] {i v w j : S} {K A P : Matrix S S ℝ}
      {L M l m : ℕ} {t u : ℝ}
      (pre : Route r a δ ζ i K v L M t) (post : Route r a δ ζ w P j l m u)
      (mark : Subkernel A) (stage : U ≤ A v w) :
      PaidPath U r a δ ζ (L+l) (M+m) (t+u) ((1/2)*(K*(A*P)) i j)

theorem PaidPath.bound {x : ℝ} (p : PaidPath U r a δ ζ L M t x)
    (hU : 0 < U) (hr : 0 < r) (ha : 0 < a) (hd : 0 < δ) (hz : 0 < ζ) :
    0 < floorValue U r a δ ζ L M t ∧ floorValue U r a δ ζ L M t ≤ x := by
  cases p with
  | step pre post mark stage => exact productive pre post mark hU stage hr ha hd hz

theorem two_draws {x y : ℝ} (p : PaidPath U r a δ ζ L M t x)
    (p' : PaidPath U r a δ ζ L M t y)
    (hU : 0 < U) (hr : 0 < r) (ha : 0 < a) (hd : 0 < δ) (hz : 0 < ζ)
    (hl : 0 < l₀) (hw : 0 < d) :
    let b := floorValue U r a δ ζ L M t
    0 < exp (-(l₀*D))*b ∧ exp (-(l₀*D))*b ≤ poisson (l₀*D) 0*x ∧
    0 < l₀*d*exp (-(l₀*D))*b ∧
    l₀*d*exp (-(l₀*D))*b ≤ poisson (l₀*d) 1 * poisson (l₀*(D-d)) 0*y := by
  obtain ⟨hb,hx⟩ := p.bound hU hr ha hd hz
  have hy := (p'.bound hU hr ha hd hz).2
  rw [(one_extra (t:=D) hl.le hw.le).1]
  have he : poisson (l₀*D) 0 = exp (-(l₀*D)) := by simp [poisson]
  rw [he]
  refine ⟨by positivity,by gcongr,by positivity,by gcongr⟩

variable {S : Type} [Fintype S] {M₀ : Matrix S S ℝ}

theorem weight_lower (hc : 0 ≤ c) (h : ∀ i j, 0 ≤ M₀ i j)
    (hb : ∀ i, ∃ j, c ≤ M₀ i j) (n : ℕ) (i : S) :
    c^n ≤ tailWeight M₀ n i := by
  induction n generalizing i with
  | zero => simp [tailWeight]
  | succ n ih =>
    rw [tailWeight,pow_succ']
    obtain ⟨j,hj⟩ := hb i
    exact (mul_le_mul hj (ih j) (pow_nonneg hc n) (h _ _)).trans
      (single_le_sum (fun j _ => mul_nonneg (h i j) (tail_nonneg h n j)) (mem_univ j))

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : Kernel S S}
    {X : ℕ → Ω → S} {alive : ℕ → Set Ω} {u : S → ℝ}

theorem consecutive (H : Observed μ X alive k M₀ u) (hc : 0 ≤ c)
    (h : ∀ i, ∃ j, c ≤ M₀ i j) (n : ℕ) :
    μ.real (alive n) = finish u (M₀^n) ∧ c^n ≤ μ.real (alive n) := by
  have hh : c^n ≤ mass u M₀ n := by
    refine le_trans (b:=(∑ i, u i)*c^n) (by rw [H.unit,one_mul]) ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (weight_lower hc H.nn h n i) (H.pos i)
  rw [measureReal_def,H.finite,ENNReal.toReal_ofReal ((pow_nonneg hc n).trans hh),finish_mass]
  exact ⟨rfl,hh⟩

theorem repeated (H : Observed μ X alive k M₀ u) (e : S → Bool)
    (hU : 0 < U) (hr : 0 < r) (ha : 0 < a) (hd : 0 < δ) (hz : 0 < ζ)
    (hl : l₀ ≤ lmax) (hD : 0 ≤ D)
    (h : ∀ i, ∃ j x, e j = !(e i) ∧ PaidPath U r a δ ζ L M t x ∧
      poisson (l₀*D) 0*x ≤ M₀ i j) :
    let b := floorValue U r a δ ζ L M t
    0 < b ∧ (∀ i, ∃ j, e j = !(e i) ∧ exp (-(l₀*D))*b ≤ M₀ i j) ∧
    ∀ n : ℕ, μ.real (alive n) = finish u (M₀^n) ∧
      (exp (-(lmax*D))*b)^n ≤ μ.real (alive n) := by
  intro b
  have hb : 0 < b := by unfold b floorValue; positivity
  have hi (i : S) : ∃ j, e j = !(e i) ∧ exp (-(l₀*D))*b ≤ M₀ i j := by
    obtain ⟨j,x,hj,hp,hk⟩ := h i
    have hx := (hp.bound hU hr ha hd hz).2
    have he : poisson (l₀*D) 0 = exp (-(l₀*D)) := by simp [poisson]
    rw [he] at hk
    exact ⟨j,hj,(mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans hk⟩
  refine ⟨hb,hi,consecutive H (by positivity) ?_⟩
  intro i
  obtain ⟨j,_,hj⟩ := hi i
  exact ⟨j,(mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hl hD))) hb.le).trans hj⟩

end RenewableSelfRevision.JointLearning

