import RenewableSelfRevision.Learning.AFM
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.Abel

open Set

noncomputable section

namespace RenewableSelfRevision.Learning

variable {B : Type*}

def chooseBundle (ok : B → Prop) [DecidablePred ok] (s : B → ℝ) : List B → Option B
  | [] => none
  | a :: l => if ok a then
      match chooseBundle ok s l with
      | none => some a
      | some b => if s b ≤ s a then some a else some b
    else chooseBundle ok s l

def chosen (ok : B → Prop) (s : B → ℝ) (l : List B) : Option B → Prop
  | none => ∀ b ∈ l, ¬ok b
  | some a => a ∈ l ∧ ok a ∧ ∀ b ∈ l, ok b → s b ≤ s a

theorem chosen_spec (ok : B → Prop) [DecidablePred ok] (s : B → ℝ) (l : List B) :
    chosen ok s l (chooseBundle ok s l) := by
  induction l with
  | nil => simp [chooseBundle,chosen]
  | cons a l ih =>
    rw [chooseBundle]
    cases he : chooseBundle ok s l with
    | none =>
      rw [he] at ih
      unfold chosen at ih
      by_cases ha : ok a
      · simp only [if_pos ha, chosen, List.mem_cons]
        exact ⟨Or.inl trivial,ha, by rintro x (rfl|hx) h; exact le_rfl; exact (ih x hx h).elim⟩
      simp only [if_neg ha, chosen, List.mem_cons]
      rintro x (rfl|hx)
      · exact ha
      · exact ih x hx
    | some b =>
      rw [he] at ih
      unfold chosen at ih
      by_cases ha : ok a
      · simp only [if_pos ha]
        split
        · rename_i h
          refine ⟨by simp,ha,?_⟩
          intro x hx hx'
          rcases List.mem_cons.mp hx with rfl|hx
          · exact le_rfl
          exact (ih.2.2 x hx hx').trans h
        · rename_i h
          refine ⟨List.mem_cons.mpr (Or.inr ih.1),ih.2.1,?_⟩
          intro x hx hx'
          rcases List.mem_cons.mp hx with rfl|hx
          · exact le_of_not_ge h
          exact ih.2.2 x hx hx'
      rw [if_neg ha]
      refine ⟨List.mem_cons.mpr (Or.inr ih.1),ih.2.1,?_⟩
      intro x hx hx'
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (ha hx').elim
      exact ih.2.2 x hx hx'

/-- The stored record is the controller's finite internal code. -/
theorem internal_choice {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [Finite C] [MeasurableSingletonClass C] [MeasurableSpace B] {record : Ω → C}
    (hm : Measurable record) (decision : C → B) : Measurable (decision ∘ record) :=
  (measurable_of_finite decision).comp hm

def gate {I : Type*} (paid : B → Prop) (s : B → ℝ) (u : ℝ) (f : B → I → ℝ) (b : B) :=
  paid b ∧ u < s b ∧ ∀ i, 0 ≤ f b i

theorem certified_choice {I : Type*} (paid : B → Prop) (s S : B → ℝ) (base u : ℝ)
    (f F : B → I → ℝ) (l : List B) (b : B) [DecidablePred (gate paid s u f)]
    (hb : chooseBundle (gate paid s u f) s l = some b)
    (h0 : base ≤ u) (hs : ∀ a ∈ l, s a ≤ S a) (hf : ∀ a ∈ l, ∀ i, f a i ≤ F a i) :
    paid b ∧ base < S b ∧ ∀ i, 0 ≤ F b i := by
  have hh := chosen_spec (gate paid s u f) s l
  rw [hb,chosen] at hh
  exact ⟨hh.2.1.1, h0.trans_lt (hh.2.1.2.1.trans_le (hs b hh.1)),
    fun i => (hh.2.1.2.2 i).trans (hf b hh.1 i)⟩

/-- Each credit in c and debit in d is one ordered operation, allowing separate
debit and credit steps by a zero component. A guard may be more restrictive. -/
theorem paid_prefix {W : ℝ} (x d c : ℕ → ℝ) (n : ℕ)
    (hx : x 0 ∈ Icc 0 W) (hg : ∀ k < n, d k ≤ x k)
    (hc : ∀ k < n, 0 ≤ c k)
    (hs : ∀ k < n, x (k+1) = min W (x k - d k + c k)) :
    ∀ k ≤ n, x k ∈ Icc 0 W := by
  intro k hk
  cases k with
  | zero => exact hx
  | succ k =>
    rw [hs k hk]
    exact ⟨le_min (hx.1.trans hx.2) (add_nonneg (sub_nonneg.mpr (hg k hk)) (hc k hk)), min_le_left _ _⟩

theorem tolerance {Y : Type*} [PseudoMetricSpace Y] {x y u v : Y} {e a : ℝ}
    (hx : dist x u ≤ e) (hy : dist y v ≤ e) (hu : dist u v ≤ a) :
    dist x y ≤ a + 2*e := by
  rw [dist_comm y v] at hy
  linarith [dist_triangle x u y, dist_triangle u v y]

theorem actual_gain {b p q B P C a e : ℝ}
    (hb : |b-B| ≤ e) (hp : |p-P| ≤ e) (ha : a*(B-C) ≤ B-P) :
    a*(B-C)-2*e-(q-p) ≤ b-q := by
  rw [abs_le] at hb hp
  linarith

theorem physical_ratio {b p q c B P C a e : ℝ}
    (hb : |b-B| ≤ e) (hp : |p-P| ≤ e) (hc : |c-C| ≤ e) (ha : a*(B-C) ≤ B-P)
    (hh : 2*e < B-C) (hn : 0 ≤ a*(B-C)-2*e-(q-p)) :
    0 < b-c ∧ (a*(B-C)-2*e-(q-p))/(B-C+2*e) ≤ (b-q)/(b-c) := by
  have he := actual_gain (q := q) hb hp ha
  rw [abs_le] at hb hc
  have h : 0 < b-c := by linarith
  exact ⟨h, div_le_div₀ (hn.trans he) he h (by linarith)⟩

/-- Retain the common baseline error on both sides. -/
theorem physical_ratio_sharp {b p q c B P C a e : ℝ}
    (hb : |b-B| ≤ e) (hp : |p-P| ≤ e) (hc : |c-C| ≤ e) (ha : a*(B-C) ≤ B-P)
    (hh : 2*e < B-C) (hn : 0 ≤ a*(B-C)-2*e-(q-p)) :
    min ((a*(B-C)-2*e-(q-p))/(B-C)) ((a*(B-C)-(q-p))/(B-C+2*e)) ≤
      (b-q)/(b-c) := by
  rw [abs_le] at hb hp hc
  have h : 0 < b-c := by linarith
  have h1 : 0 < B-C := by linarith
  have h2 : 0 < B-C+2*e := by linarith
  rcases le_total (a*(B-C)-2*e-(q-p)) (B-C) with hl | hl
  · apply min_le_of_left_le
    rw [div_le_div_iff₀ h1 h]
    nlinarith only [mul_nonneg hn (show 0 ≤ c-C+e by linarith),
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ b-B+e by linarith),
      mul_le_mul_of_nonneg_right (show a*(B-C) ≤ B-p+e by linarith) h1.le]
  apply min_le_of_right_le
  rw [div_le_div_iff₀ h2 h]
  nlinarith only [mul_nonneg (show 0 ≤ a*(B-C)-(q-p) by linarith) (show 0 ≤ c-C+e by linarith),
    mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ B+e-b by linarith),
    mul_le_mul_of_nonneg_right (show a*(B-C) ≤ B-p+e by linarith) h2.le]


theorem adverse_endpoints (B P C e Ω : ℝ) (he : 0 ≤ e) :
    ∃ b p q c, |b-B| ≤ e ∧ |p-P| ≤ e ∧ |c-C| ≤ e ∧ q-p = Ω ∧
        (b-q)/(b-c) = min ((B-P-2*e-Ω)/(B-C)) ((B-P-Ω)/(B-C+2*e)) := by
  rcases le_total ((B-P-2*e-Ω)/(B-C)) ((B-P-Ω)/(B-C+2*e)) with h | h
  · rw [min_eq_left h]
    refine ⟨B-e,P+e,P+e+Ω,C-e,?_,?_,?_,?_,?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · ring
    congr 1 <;> ring
  rw [min_eq_right h]
  refine ⟨B+e,P+e,P+e+Ω,C-e,?_,?_,?_,?_,?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · ring
  congr 1 <;> ring

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

def residual (p c : X → ℝ) (a b : Y) (z : X) := p z • a + c z • b

theorem deployed (p c : X → ℝ) (zp zc : X)
    (hpp : p zp = 1) (hpc : p zc = 0) (hcp : c zp = 0) (hcc : c zc = 1)
    (x a b d₀ d : Y) :
    let S := residual p c a b
    let T := residual p c (a-d) (b+d₀-d)
    x+d+T zc = x+d₀+S zc ∧ x+d+T zp = x+S zp ∧
    ∀ z, p z = 0 → c z = 0 → T z = 0 ∧ S z = 0 := by
  simp only [residual, hpp,hpc,hcp,hcc,one_smul,zero_smul,add_zero,zero_add]
  exact ⟨by abel,by abel,fun z hp hc => by simp [hp,hc]⟩

theorem physical_first (π : Y →ₗ[ℝ] ℝ) (x a d : Y) (ha : π a = 0) (hd : π d = 0) :
    π (a-d) = 0 ∧ π (x+d) = π x ∧ π (x+d+(a-d)) = π (x+d) := by
  simp [ha,hd]

theorem paid_cleanup (p c : X → ℝ) (a b : Y) (z : X) (hc : c z = 0) :
    residual p c a 0 z = residual p c a b z := by
  simp [residual,hc]

omit [Module ℝ Y] in
theorem frozen_shift (f : Y → ℝ) (x d b : Y) :
    (fun y => f (y-b)) (x+d+b) = f (x+d) := by simp

end RenewableSelfRevision.Learning


