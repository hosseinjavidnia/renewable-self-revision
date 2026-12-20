import RenewableSelfRevision.Ensemble.High

open Real Set MeasureTheory Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Formation RenewableSelfRevision.Hardware.Interrupt
noncomputable section
namespace RenewableSelfRevision.Ensemble

def pairC (g R H L : ℝ) (s : Bool) (x : Bool × Bool) :=
  g*R*(if x.1 = s then H else L)*race 50*race (if x.2 = s then 5 else 3)

def blindC (g R H L : ℝ) :=
  g*R*(H*race 50*race 5+L*race 50*race 3)/2

theorem aligned {g R H L : ℝ} (hg : 0 < g) (hR : 0 < R) (h : L < H) (x : Bool × Bool) :
    let a := (pairC g R H L true x + pairC g R H L false x)/2
    a ≤ blindC g R H L ∧ (a=blindC g R H L ↔ x.1=x.2) := by
  intro a
  have he := mul_pos (mul_pos (mul_pos (mul_pos hg hR)
    (sub_pos.mpr h)) (show 0 < race 50 by linarith [paired.2.2.2.2]))
    (show 0 < race 5 - race 3 by linarith [paired.2.2.2.1])
  rcases x with ⟨i,j⟩
  cases i <;> cases j <;> simp [a,pairC,blindC] <;> constructor <;> linarith

theorem pairX (g R v : ℝ) : (g*R*v+g*R*(1-v))/2 = g*R/2 := by ring

/-- Assign the absent branch its nonnegative potential service value
with the same setting as the surviving branch. The support restriction
is on what the final actuator actually does on the coupled prefixes. -/
theorem fill {A : Type*} (p : Bool → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) {b : ℝ} (h : ∀ a, (p true a+p false a)/2 ≤ b)
    (a : A) (x y : Bool) (s t : ℝ)
    (hs : s ≤ if x then p true a else 0) (ht : t ≤ if y then p false a else 0) :
    (s+t)/2 ≤ b := by
  have he : s ≤ p true a := hs.trans (by split;exact le_rfl;exact hp _ _)
  have hh : t ≤ p false a := ht.trans (by split;exact le_rfl;exact hp _ _)
  linarith [h a]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem capped {s b D : ℝ} {a : Set Ω} (ha : MeasurableSet a)
    (f : Ω → ℝ) (hi : Integrable f μ)
    (hl : ∀ x ∉ a, f x ≤ b) (hh : ∀ x ∈ a, f x ≤ D)
    (h : s ≤ ∫ x, f x ∂μ) :
    s ≤ b+(D-b)*μ.real a := by
  have he : s ≤ ∫ x, b + a.indicator (fun _ => D-b) x ∂μ := by
    refine h.trans (integral_mono hi ((integrable_const b).add ((integrable_const _).indicator ha)) ?_)
    intro x
    by_cases hw : x ∈ a
    · simp [hw];exact hh _ hw
    simp [hw];exact hl _ hw
  rw [integral_add (integrable_const _) ((integrable_const _).indicator ha),integral_const,
    measureReal_univ_eq_one,one_smul,integral_indicator_const _ ha,smul_eq_mul,mul_comm (μ.real a)] at he
  exact he

theorem physical_bound {q : ℝ} (hq : 0.995 ≤ q) :
    (0.819:ℝ)/2 + 0.001 + 0.001 + (1-q) < 0.507 ∧
    (0.95+0.05:ℝ)/2 + 0.001 + (1-q) < 0.507 := by
  constructor <;> linarith

theorem untyped {D R s c : ℝ} (hd : 0 < D) (hc : 0 < c) (hs : 0 < s)
    (h : 1.045*((0.507+D)/2) < R) (k : ℕ)
    (E : Set Ω) (he : μ.real E ≤ s)
    (w : ℕ → List (Event Ω)) (hw : ∀ n, (w n).length = n)
    (hd' : ∀ n e, e ∈ w n → Disjoint e.1 e.2)
    (hp : ∀ n, bound μ 0.507 D E (w n))
    (S : ℕ → Set Ω) (hh : ∀ n, S n ⊆ E)
    (ht : ∀ n ω, ω ∈ S n → ∀ e ∈ w n, ω ∈ e.1 ∪ e.2) :
    ∀ᶠ n in atTop, c*s*comparisonTerm k R n ≤ μ.real (S n) →
      c/2*s*comparisonTerm k R n ≤ μ.real {ω | ω ∈ S n ∧ n/16 < count (w n) ω} := by
  let a := (0.507+D)/2
  have ha : 0 < a := by unfold a;positivity
  have hr : 0 < R := (show 0 < 1.045*a by positivity).trans h
  filter_upwards [suppress (K:=1) (show 0 ≤ 1.045*a by positivity) h (half_pos hc)] with n hn
  intro h₀
  let A := {ω | ω ∈ S n ∧ n/16 < count (w n) ω}
  have hw' : S n ⊆ passed E (w n) (n/16) ∪ A := by
    intro ω hω
    rcases le_or_gt (count (w n) ω) (n/16) with hm|hm
    · exact Or.inl ((counted (hd' n) _ E _).mpr ⟨hh n hω,ht n ω hω,hm⟩)
    exact Or.inr ⟨hω,hm⟩
  have hw'' := weighted (z:=1/2) (by norm_num) (by norm_num : (0:ℝ) ≤ 0.507)
    hd.le (hp n) (n/16)
  rw [hw,show price (1/2) 0.507 D = a by unfold price a;ring] at hw''
  have hg := mul_le_mul_of_nonneg_left (hw''.trans
    (mul_le_mul_of_nonneg_left he (pow_pos ha n).le)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1.045) n)
  rw [←mul_assoc,←mul_assoc,←mul_pow] at hg
  have hu := (le_mul_of_one_le_left measureReal_nonneg (count16 n)).trans hg
  have h₁ := (h₀.trans (measureReal_mono hw')).trans (measureReal_union_le _ _)
  have h₂ : R^n ≤ comparisonTerm k R n :=
    le_mul_of_one_le_left (pow_pos hr n).le (one_le_pow₀ (by simp))
  change _ ≤ μ.real A
  linarith [mul_le_mul_of_nonneg_right hn.le hs.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hc hs).le]
end RenewableSelfRevision.Ensemble
