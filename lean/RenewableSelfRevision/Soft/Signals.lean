import RenewableSelfRevision.Soft.Compare
import RenewableSelfRevision.Markov.Outer

/-! A changed edge can destroy arbitrary stock. Only its gain has to be
bounded. The comparison chain is tested on its first n potential letters,
including any inserted visits. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve
variable {S A X ι : Type*} [Fintype A] (Q : Law S A) (R : Rule S A X)

def single (U : ι → S → A → ℝ) (j : ι) (i : S) (a : A) := [U j i a]

structure Rules (G : Set (ι → ℝ)) (B K : ℝ) (U : ι → S → A → ℝ)
    (H : S → A → ℝ) (x : X → ι → ℝ) : Prop where
  pos : 0 ≤ K
  base : stationary Q R
  debit : ∀ l i a, U l i a ≤ K
  score : ∀ i a, -K ≤ H i a
  scoreCap : ∀ i a, H i a ≤ K
  ref : ∀ i z a j z' r, R i z a j z' r false →
    r = H i a ∧ ∀ l, x z l + U l i a ≤ x z' l
  changed : ∀ i z a j z' r, R i z a j z' r true →
    r ≤ K ∧ ∀ l, x z l - K ≤ x z' l
  nn : ∀ z, 0 ≤ x z
  test : ∀ i z a j z' r c, R i z a j z' r c → inRegion G B (x z')

theorem Extension.size {M n i z b r k} (h : Extension Q R M n i z b r k) :
    n ≤ b.length ∧ b.length ≤ n+M*k := by
  induction h with
  | nil => simp
  | @cons n i z a j z' r c d w t k _ hb _ ih =>
    rw [List.length_cons,List.length_append,Nat.mul_add]
    cases c with
    | false => simp only [hb.2.2 rfl,List.length_nil,Bool.toNat_false,Nat.mul_zero]; omega
    | true => simp only [Bool.toNat_true,Nat.mul_one]; have h := hb.2.1; omega

theorem bounded_below (H : S → A → ℝ) {K : ℝ} (hh : ∀ i a, -K ≤ H i a)
    (i : S) (b : List A) : -(b.length*K) ≤ Q.accumulated H i b := by
  induction b generalizing i with
  | nil => simp [accumulated]
  | cons a b ih =>
    rw [List.length_cons,Nat.cast_succ,accumulated]
    linarith [hh i a,ih (Q.dest i a)]

theorem bounded_above (H : S → A → ℝ) {K : ℝ} (hh : ∀ i a, H i a ≤ K)
    (i : S) (b : List A) : Q.accumulated H i b ≤ b.length*K := by
  induction b generalizing i with
  | nil => simp [accumulated]
  | cons a b ih =>
    rw [List.length_cons,Nat.cast_succ,accumulated]
    linarith [hh i a,ih (Q.dest i a)]

variable {Q R} {G : Set (ι → ℝ)} {B K : ℝ} {U : ι → S → A → ℝ}
    {H : S → A → ℝ} {x : X → ι → ℝ} {M n : ℕ} {i : S} {z : X} {b : List A} {r : ℝ} {k : ℕ}

theorem Rules.full_score (s : Rules Q R G B K U H x) (h : Extension Q R M n i z b r k) :
    r ≤ Q.accumulated H i b + (M+2:ℝ)*K*k := by
  induction h with
  | nil => simp [accumulated]
  | @cons n i z a j z' r c d w t k he hb _ ih =>
    rw [accumulated,accumulated_append,hb.1]
    cases c with
    | false =>
      rw [hb.2.2 rfl,accumulated,(s.ref _ _ _ _ _ _ he).1]
      simp only [Bool.toNat_false,zero_add]
      linarith
    | true =>
      simp only [Bool.toNat_true,Nat.cast_add,Nat.cast_one]
      have h' : (d.length:ℝ) ≤ M := by exact_mod_cast hb.2.1
      linarith [s.score i a,(s.changed _ _ _ _ _ _ he).1,mul_le_mul_of_nonneg_right h' s.pos,
        bounded_below Q H s.score (Q.dest i a) d]

theorem Rules.first_score (s : Rules Q R G B K U H x) (h : Extension Q R M n i z b r k) :
    r ≤ Q.accumulated H i (b.take n) + (2*M+2:ℝ)*K*k := by
  have hs := s.full_score h
  have hh := Extension.size Q R h
  have ht : ((b.drop n).length:ℝ) ≤ M*(k:ℝ) := by
    exact_mod_cast (show (b.drop n).length ≤ M*k by rw [List.length_drop]; omega)
  have he := Q.accumulated_append H i (b.take n) (b.drop n)
  rw [List.take_append_drop] at he
  linarith [bounded_above Q H s.scoreCap (Q.last i (b.take n)) (b.drop n),
    mul_le_mul_of_nonneg_right ht s.pos]

end RenewableSelfRevision.Soft
