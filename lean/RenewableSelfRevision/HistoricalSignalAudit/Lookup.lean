import RenewableSelfRevision.HistoricalInformation.Circuit
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Lookup
open HistoricalInformation Finset
open scoped Classical

variable {X J S A : Type*}

def encode (x : X) (y : X) := decide (x=y)
theorem injective : Function.Injective (encode (X:=X)) := by
  intro x y h
  have he := congrFun h y
  simpa [encode] using he

variable [Fintype X] [Fintype J]

/-- Every input has a finite collection of rational outputs. Row bits
are written simultaneously for all queries and all rational codewords. -/
theorem table (f : X → J → ℚ) :
    ∃ B : Finset ℚ,∃ gates : J → B → Logic X,
      ∀ x j,(∑ y : B,if eval (gates j y) (encode x) then y.val else 0) = f x j := by
  let B := univ.image (fun z : X × J => f z.1 z.2)
  let eq (j : J) (y : B) (v : X → Bool) := decide (∃ x,encode x=v ∧ f x j=y.val)
  choose g hg using (fun j y => synthesis (eq j y))
  refine ⟨B,g,?_⟩
  intro x j
  have he : f x j ∈ B := mem_image.mpr ⟨(x,j),mem_univ _,rfl⟩
  let y : B := ⟨f x j,he⟩
  rw [sum_eq_single y]
  · have hh : ∃ t,encode t=encode x ∧ f t j = y.val := ⟨x,rfl,rfl⟩
    rw [hg]
    unfold eq
    rw [decide_eq_true hh,if_pos rfl]
  · intro z _ hz
    have hh : ¬∃ t,encode t=encode x ∧ f t j=z.val := by
      rintro ⟨t,ht,hu⟩
      obtain rfl := injective ht
      exact hz (Subtype.ext hu.symm)
    rw [hg]
    unfold eq
    rw [decide_eq_false hh,if_neg (by decide)]
  simp

variable [Fintype S] [Fintype A]
    (P : S → A → S → ℚ)

def weight : ∀ {n : ℕ},(Fin n → A) → S → (Fin n → S) → ℚ
  | 0,_,_,_ => 1
  | _+1,a,x,w => P x (a 0) (w 0)*weight (Fin.tail a) (w 0) (Fin.tail w)

omit [Fintype A] [Fintype S] in
theorem nonnegative (h : ∀ x a y,0 ≤ P x a y) {n : ℕ}
    (a : Fin n → A) (x : S) (w : Fin n → S) : 0 ≤ weight P a x w := by
  induction n generalizing x with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    exact mul_nonneg (h _ _ _) (ih _ _ _)

omit [Fintype A] in
theorem total (h : ∀ x a,∑ y,P x a y=1) {n : ℕ}
    (a : Fin n → A) (x : S) : ∑ w,weight P a x w = 1 := by
  induction n generalizing x with
  | zero => simp [weight]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => S)) (weight P a x),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,Fin.cons_zero,Fin.tail_cons,
      ←mul_sum,ih,mul_one,h]

abbrev Query (S A : Type*) (T : ℕ) :=
  Σ i : Fin (T+1), (Fin i.val → A) × Finset (Fin i.val → S)

def read (T : ℕ) (x : S) (q : Query S A T) := ∑ w ∈ q.2.2,weight P q.2.1 x w

theorem rational (T : ℕ) :
    ∃ B : Finset ℚ,∃ gates : Query S A T → B → Logic S,
      ∀ x j,(∑ y : B,if eval (gates j y) (encode x) then y.val else 0) = read P T x j :=
  table (read P T)

theorem stages (d : ℕ) :
    Fintype.card ((Fin d → Bool) × (Fin d → Bool) × (Fin d → Bool)) = 2^(3*d) := by
  simp [pow_mul',pow_succ]
  ring

end RenewableSelfRevision.HistoricalSignalAudit.Lookup
