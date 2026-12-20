import RenewableSelfRevision.Entry.Transfer

/-! A paid entry followed by a fixed successful history and an endpoint
test, with the original history probabilities throughout. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper Markov Markov.Law
open scoped Topology Classical
variable {S A : Type*}

structure Trial (S A : Type*) where
  steps : ℝ → ℕ → ℕ
  price : ℝ → ℕ → ℝ
  start : ℝ → ℕ → S
  terminal : ℝ → ℕ → List A → ℝ
  admissible : ℝ → ℕ → List A → Prop
  discrepancy : ℝ → ℕ → List A → ℝ
  clock : ∀ᶠ B in atTop, Clock (steps B)
  paid : ∀ᶠ B in atTop, Cost (price B)
  nonneg : ∀ B n, 0 ≤ price B n
  prob : ∀ B n w, 0 ≤ terminal B n w ∧ terminal B n w ≤ 1

namespace Trial
variable [Fintype A] (T : Trial S A) (p : S → List A → ℝ)

def accepted (B ε : ℝ) (n : ℕ) (w : List A) :=
  T.admissible B n w ∧ T.discrepancy B n w ≤ n * ε

def result (B ε : ℝ) (n : ℕ) :=
  T.price B n * ∑ w ∈ histories A (T.steps B n),
    if T.accepted B ε n w then p (T.start B n) w * T.terminal B n w else 0

def upper (F : ℝ → ℝ → S → List A → Prop) :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    ∀ w, List.length w = T.steps B n → 0 < p (T.start B n) w →
      T.accepted B ε n w → F B (2*ε) (T.start B n) w

def lower (G : ℝ → ℝ → S → List A → Prop) :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    ∀ w, List.length w = T.steps B n → 0 < p (T.start B n) w →
      G B (ε/2) (T.start B n) w → T.accepted B ε n w ∧ δ ≤ T.terminal B n w

variable {F G : ℝ → ℝ → S → List A → Prop}

theorem growing (hp : ∀ i w, 0 ≤ p i w) : Growing (T.result p) := by
  refine Eventually.of_forall (fun B ε η _ h n => ?_)
  apply mul_le_mul_of_nonneg_left _ (T.nonneg B n)
  apply sum_le_sum
  intro w _
  have hh : T.accepted B ε n w → T.accepted B η n w :=
    fun hw => ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩
  by_cases hw : T.accepted B ε n w
  · rw [if_pos hw,if_pos (hh hw)]
  · rw [if_neg hw]
    split
    · exact mul_nonneg (hp _ _) (T.prob _ _ _).1
    · exact le_rfl

theorem upper_test (hp : ∀ i w, 0 ≤ p i w) (h : T.upper p F) :
    UpperTest p F (T.result p) := by
  filter_upwards [T.clock,T.paid,h] with B hc ha hb
  filter_upwards [hb] with ε he
  refine ⟨_,_,hc,ha,?_⟩
  filter_upwards [he] with n hn
  refine ⟨T.start B n,mul_le_mul_of_nonneg_left ?_ (T.nonneg B n)⟩
  apply sum_le_sum
  intro w hw
  rcases (hp (T.start B n) w).eq_or_lt with hz|hh
  · simp [← hz]
  by_cases hy : T.accepted B ε n w
  · rw [if_pos hy,if_pos (hn w ((mem_histories ..).mp hw) hh hy)]
    exact mul_le_of_le_one_right hh.le (T.prob _ _ _).2
  · rw [if_neg hy]
    split <;> simp [hh.le]

theorem lower_test (hp : ∀ i w, 0 ≤ p i w) (h : T.lower p G) :
    LowerTest p G (T.result p) := by
  filter_upwards [T.clock,T.paid,h] with B hc ha hb
  filter_upwards [hb] with ε he
  obtain ⟨δ,hd,he⟩ := he
  refine ⟨_,_,hc,ha.mul_constant hd,?_⟩
  filter_upwards [he] with n hn
  refine ⟨T.start B n,?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (T.nonneg B n)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro w hw
  rcases (hp (T.start B n) w).eq_or_lt with hz|hh
  · simp [← hz]
  by_cases hy : G B (ε/2) (T.start B n) w
  · obtain ⟨hy',hg⟩ := hn w ((mem_histories ..).mp hw) hh hy
    rw [if_pos hy,if_pos hy',mul_comm]
    exact mul_le_mul_of_nonneg_left hg hh.le
  · rw [if_neg hy,mul_zero]
    split
    · exact mul_nonneg hh.le (T.prob _ _ _).1
    · exact le_rfl

theorem terminal_estimates {b c : ℝ} (hp : ∀ i w, 0 ≤ p i w)
    (hu : ∀ r, c < r → Ordered p F b r) (hl : ∀ r, r < c → OrderedLower p G b r)
    (hf : T.upper p F) (hg : T.lower p G) :
    Estimates (T.result p) b c :=
  transfer hu hl (T.growing p hp) (T.upper_test p hp hf) (T.lower_test p hp hg)

end Trial
end RenewableSelfRevision.Entry
