import RenewableSelfRevision.Hardware.Dose

open Real Set MeasureTheory
noncomputable section
namespace RenewableSelfRevision.Hardware.Interrupt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B D z : ℝ}

/-- The two columns describe service with no paid change, and service
with a paid change. They need not be independent across time. -/
abbrev Event (Ω : Type*) := Set Ω × Set Ω

def passed (E : Set Ω) : List (Event Ω) → ℕ → Set Ω
  | [],_ => E
  | e::w,0 => passed (E ∩ e.1) w 0
  | e::w,k+1 => passed (E ∩ e.1) w (k+1) ∪ passed (E ∩ e.2) w k

/-- Sufficient row bounds on all binary prefixes, including null ones. -/
def bound (μ : Measure Ω) (B D : ℝ) (E : Set Ω) : List (Event Ω) → Prop
  | [] => True
  | e::w =>
    μ.real (E ∩ e.1) ≤ B*μ.real E ∧
    μ.real (E ∩ e.1) + μ.real (E ∩ e.2) ≤ D*μ.real E ∧
    bound μ B D (E ∩ e.1) w ∧ bound μ B D (E ∩ e.2) w

def price (z B D : ℝ) := (1-z)*B+z*D

theorem weight {m s t : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (hs : s ≤ B*m) (ht : s+t ≤ D*m) :
    s+z*t = (1-z)*s+z*(s+t) ∧ s+z*t ≤ price z B D * m := by
  refine ⟨by ring,?_⟩
  unfold price
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hz.2),
    mul_le_mul_of_nonneg_left ht hz.1.le]

omit [IsProbabilityMeasure μ] in
theorem weighted (hz : z ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ B) (hd : 0 ≤ D)
    {E : Set Ω} {w : List (Event Ω)} (h : bound μ B D E w) (k : ℕ) :
    z^k * μ.real (passed E w k) ≤ price z B D ^ w.length * μ.real E := by
  have hp := hz.1
  have he := sub_nonneg.mpr hz.2
  have hr : 0 ≤ price z B D := by unfold price;positivity
  induction w generalizing E k with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul,passed]
    exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hp.le hz.2)
  | cons e w ih =>
    obtain ⟨hs,ht,h₀,h₁⟩ := h
    have hu := mul_le_mul_of_nonneg_left (weight hz hs ht).2
      (pow_nonneg hr w.length)
    rw [List.length_cons,pow_succ,mul_assoc]
    refine le_trans ?_ hu
    cases k with
    | zero =>
      rw [passed]
      exact (ih h₀ 0).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hp.le measureReal_nonneg)) (pow_nonneg hr _))
    | succ k =>
      rw [passed]
      apply le_trans (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (pow_nonneg hp.le _))
      rw [mul_add,mul_add,mul_left_comm _ z]
      apply add_le_add (ih h₀ _)
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih h₁ _) hp.le

theorem sparse (hz : z ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ B) (hd : 0 ≤ D)
    {w : List (Event Ω)} (h : bound μ B D Set.univ w) (k : ℕ) :
    μ.real (passed univ w k) ≤ (z^k)⁻¹ * price z B D ^ w.length := by
  rw [←div_eq_inv_mul,le_div_iff₀ (pow_pos hz.1 _),mul_comm]
  simpa [measureReal_univ_eq_one] using weighted hz hb hd h k

end RenewableSelfRevision.Hardware.Interrupt


namespace RenewableSelfRevision.Hardware.Interrupt

open scoped Classical
variable {Ω : Type*}

def count (w : List (Event Ω)) (ω : Ω) := (w.filter fun e => decide (ω ∈ e.2)).length

theorem counted {w : List (Event Ω)} (h : ∀ e ∈ w, Disjoint e.1 e.2) (k : ℕ)
    (E : Set Ω) (ω : Ω) :
    ω ∈ passed E w k ↔ ω ∈ E ∧ (∀ e ∈ w, ω ∈ e.1 ∪ e.2) ∧ count w ω ≤ k := by
  induction w generalizing E k with
  | nil => simp [passed,count]
  | cons e w ih =>
    have he := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases hz : ω ∈ e.2
    · have hh : ω ∉ e.1 := fun hg => Set.disjoint_left.mp (h e List.mem_cons_self) hg hz
      cases k <;> simp [passed,he,hz,hh,count]
    cases k <;> simp [passed,he,hz,count] <;> tauto

variable {z c b : ℝ} {m k n : ℕ}

theorem rate (hz : 0 < z) (hc : 1 ≤ c) (hb : 0 ≤ b) (he : 1 ≤ z*c^m)
    (hk : k*m ≤ n) : (z^k)⁻¹*b^n ≤ (c*b)^n := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  apply le_trans _ (pow_le_pow_right₀ hc hk)
  rw [inv_le_iff_one_le_mul₀ (pow_pos hz _),mul_comm k m,pow_mul,←mul_pow]
  exact one_le_pow₀ (by rwa [mul_comm])

theorem lever :
    1 ≤ (0.1:ℝ)*1.008^500 ∧ 1 ≤ (0.5:ℝ)*1.032^32 := by
  have hh : (2:ℝ) ≤ 1.008^125 := by
    have hm := one_add_mul_le_pow (show (-2:ℝ) ≤ 0.008 by norm_num) 125
    rw [show (1:ℝ)+0.008 = 1.008 by norm_num] at hm
    exact le_trans (by norm_num) hm
  have he : (2:ℝ) ≤ 1.032^32 := by norm_num
  constructor
  · rw [show 500=125*4 from rfl,pow_mul]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hh _) (by norm_num))
  linarith

theorem factors :
    price 0.1 (0.778+0.001) (0.819+0.001) = 0.7831 ∧
    price 0.1 (0.500+0.001) (0.950+0.001) = 0.546 ∧
    price 0.5 0.5 1 = 0.75 ∧
    (1.008:ℝ)*0.7831 < 0.79 ∧ (1.008:ℝ)*0.546 < 0.91 ∧ (1.032:ℝ)*0.75 < 0.79 := by
  norm_num [price]

end RenewableSelfRevision.Hardware.Interrupt
