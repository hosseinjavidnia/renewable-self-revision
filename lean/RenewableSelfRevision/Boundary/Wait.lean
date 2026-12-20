import RenewableSelfRevision.Boundary.Clocks
import RenewableSelfRevision.Boundary.Response

noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Set Real Finset
open scoped Classical

namespace Clock

variable {a b T : ℝ}

theorem completion (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    ((timer a).prod (clocks (fun _ : Unit => b))).real
      (first (fun _ => b) T) = Renewal.pulse a b T := by
  rw [entrance ha (fun _ => hb) ht,Renewal.pulse_eq T ha hb]
  simp
  left
  ring

theorem quiet_measurable (a t : ℝ) : MeasurableSet (quiet a t) := by
  by_cases h : 0 < a
  · simpa only [quiet,h,true_implies] using (measurableSet_Ioi (a:=t))
  simp [quiet,h]

theorem padded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set X) (ha : 0 ≤ a) (ht : 0 ≤ T) :
    (μ.prod (timer a)).real (S ×ˢ quiet a T) = μ.real S * exp (-(a*T)) := by
  rw [measureReal_def,Measure.prod_prod,one ha ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (exp_pos _).le]
  rfl

def shared (a b : ℝ) := (timer b).prod (timer (a-b))
def slow (b T : ℝ) := (quiet b T) ×ˢ (univ : Set ℝ)
def fast (a b T : ℝ) := (quiet b T) ×ˢ quiet (a-b) T

theorem marginals (hb : 0 ≤ b) (hab : b ≤ a) (ht : 0 ≤ T) :
    (shared a b).real (slow b T) = exp (-(b*T)) ∧
    (shared a b).real (fast a b T) = exp (-(a*T)) := by
  constructor
  · rw [shared,slow,measureReal_def,Measure.prod_prod,measure_univ,mul_one,one hb ht,
      ENNReal.toReal_ofReal (exp_pos _).le]
  rw [shared,fast,padded _ (sub_nonneg.mpr hab) ht,measureReal_def,one hb ht,
    ENNReal.toReal_ofReal (exp_pos _).le,←exp_add]
  congr 1
  ring

theorem excess (hab : b ≤ a) (ht : 0 ≤ T) :
    (shared a b).real ((univ : Set ℝ) ×ˢ (quiet (a-b) T)ᶜ) =
      1-exp (-((a-b)*T)) ∧ 1-exp (-((a-b)*T)) ≤ (a-b)*T := by
  constructor
  · rw [shared,measureReal_def,Measure.prod_prod,measure_univ,one_mul]
    change (timer _).real _ = _
    rw [measureReal_compl (quiet_measurable _ _),measureReal_univ_eq_one,measureReal_def,
      one (sub_nonneg.mpr hab) ht,ENNReal.toReal_ofReal (exp_pos _).le]
  linarith [add_one_le_exp (-((a-b)*T))]

theorem agree (a b T t : ℝ) (ht : t ≤ T) (z : ℝ × ℝ)
    (hz : z ∉ (univ : Set ℝ) ×ˢ (quiet (a-b) T)ᶜ) :
    z ∈ slow b t ↔ z ∈ fast a b t := by
  have hh : z.2 ∈ quiet (a-b) T :=
    by_contra fun h => hz ⟨mem_univ _,h⟩
  exact ⟨fun h => ⟨h.1,fun hp => ht.trans_lt (hh hp)⟩,fun h => ⟨h.1,mem_univ _⟩⟩

end Clock

theorem conditional_product {q c : ℕ → ℝ} (hn : ∀ i, 0 ≤ c i)
    (h : ∀ i, q i * c i ≤ q (i+1)) (n : ℕ) :
    q 0 * (∏ i ∈ range n, c i) ≤ q n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (hn i)).trans (h i)

def probe (s d b v : ℝ) := s*((1-d)*b+d*v)

theorem last_probe {S D b v s d Z : ℝ} (hd : D ≤ s*d)
    (hb : b ≤ v) (hS : S = s) (hZ : Z ≤ (S-D)*b + D*v) :
    Z ≤ probe s d b v := by
  subst S
  unfold probe
  linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hb)]

theorem optional {I : Type*} (D : Menu I) (s d b v : I → ℝ) (B : ℝ) {Z : ℝ}
    (h : Z ≤ B ∨ ∃ i ∈ D.allowed, Z ≤ probe (s i) (d i) (b i) (v i)) :
    Z ≤ max B (D.best (fun i => probe (s i) (d i) (b i) (v i))) := by
  rw [le_max_iff,D.reaches]
  exact h

theorem reveals (s d b v : ℝ) : (s-s*d)*b + s*d*v = probe s d b v := by
  unfold probe
  ring

end RenewableSelfRevision.Boundary
