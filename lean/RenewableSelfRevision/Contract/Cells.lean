import RenewableSelfRevision.Perron.Bounded

/-! A local coordinate is the deficit divided by its capacity share.
Packets use those units. An actual transfer p at cell i is entered as p / aᵢ.
Each edge has a fixed ordered packet list and a paid mixing before its first packet.
The mixing rule may read the entire preceding history. -/
noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A I : Type*} [Fintype I]

def spread (D : ℝ) (x : I → ℝ) := ∀ i j, x i ≤ x j + D

structure Cells (S A I : Type*) [Fintype I] where
  share : I → ℝ
  pos : ∀ i, 0 < share i
  sum_one : ∑ i, share i = 1
  stock : I → ℝ
  nn : ∀ i, 0 ≤ stock i
  packets : S → A → List (I → ℝ)
  theta : ℝ
  theta_nn : 0 ≤ theta
  theta_lt : theta < 1
  mix : ℝ → S → List A → A → (I → ℝ) → (I → ℝ)
  mixing : ∀ B i u a x, 0 ≤ x → (∀ j, x j ≤ B) →
    let y := mix B i u a x
    0 ≤ y ∧ (∀ j, y j ≤ B) ∧ (∑ j, share j * y j) = (∑ j, share j * x j) ∧
      ∀ D, 0 ≤ D → spread D x → spread (theta*D) y

namespace Cells
variable (P : Cells S A I) {x y : I → ℝ} {D B d : ℝ} {u : List (I → ℝ)}

def total (x : I → ℝ) := ∑ i, P.share i * x i

theorem monotone : Monotone P.total :=
  fun _ _ h => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i).le

theorem total_const (r : ℝ) : P.total (fun _ => r) = r := by
  rw [total,← Finset.sum_mul,P.sum_one,one_mul]

theorem total_zero : P.total 0 = 0 := by simp [total]

theorem total_nn (hx : 0 ≤ x) : 0 ≤ P.total x :=
  P.total_zero.symm.trans_le (P.monotone hx)

theorem total_add (x y : I → ℝ) : P.total (x+y) = P.total x + P.total y := by
  simp only [total,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem total_upper (h : ∀ i, x i ≤ B) : P.total x ≤ B :=
  (P.monotone (show x ≤ fun _ => B from h)).trans_eq (P.total_const B)

theorem total_lower (h : ∀ i, B ≤ x i) : B ≤ P.total x :=
  (P.total_const B).symm.trans_le (P.monotone (show (fun _ => B) ≤ x from h))

theorem close (h : spread D x) (i : I) : x i ≤ P.total x + D :=
  sub_le_iff_le_add.mp (P.total_lower fun j => sub_le_iff_le_add.mpr (h i j))

def move (x p : I → ℝ) := fun i => max 0 (x i + p i)

def localRun (x : I → ℝ) : List (I → ℝ) → I → ℝ
  | [] => x
  | p::u => localRun (move x p) u

omit [Fintype I] in
theorem local_append (x : I → ℝ) (u v : List (I → ℝ)) :
    localRun x (u++v) = localRun (localRun x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,localRun,ih,localRun]

omit [Fintype I] in
theorem local_nn (hx : 0 ≤ x) (u : List (I → ℝ)) : 0 ≤ localRun x u := by
  induction u generalizing x with
  | nil => exact hx
  | cons p _ ih => exact ih (fun _ => le_max_left ..)

def toll (u : List (I → ℝ)) := (u.map fun p => 2 * ‖p‖).sum

theorem toll_nn (u : List (I → ℝ)) : 0 ≤ toll u := by
  induction u with
  | nil => exact le_rfl
  | cons p _ ih => exact add_nonneg (by positivity : 0 ≤ 2*‖p‖) ih

theorem toll_add (u v : List (I → ℝ)) : toll (u++v) = toll u + toll v := by
  simp [toll]

theorem toll_take (u : List (I → ℝ)) (k : ℕ) : toll (u.take k) ≤ toll u := by
  have he := toll_add (u.take k) (u.drop k)
  rw [List.take_append_drop] at he
  exact (le_add_of_nonneg_right (toll_nn _)).trans_eq he.symm

theorem step_spread (hD : 0 ≤ D) (hx : spread D x) (p : I → ℝ) :
    spread (D+2*‖p‖) (move x p) := by
  intro i j
  unfold move
  have hn (l : I) : |p l| ≤ ‖p‖ := norm_le_pi_norm p l
  exact max_le (by linarith [le_max_left (0:ℝ) (x j+p j), norm_nonneg p])
    (by linarith [hx i j,(abs_le.mp (hn i)).2,(abs_le.mp (hn j)).1,
      le_max_right (0:ℝ) (x j+p j)])

theorem step_lower (x p : I → ℝ) :
    max 0 (P.total x+P.total p) ≤ P.total (move x p) := by
  rw [← P.total_add]
  exact max_le (P.total_nn (fun _ => le_max_left ..)) (P.monotone (fun _ => le_max_right ..))

theorem spill (h : spread D (move x y)) :
    P.total (move x y) = P.total x + P.total y ∨ P.total (move x y) ≤ D := by
  by_cases hh : ∀ i, 0 ≤ x i + y i
  · have he : move x y = x+y := funext fun i => max_eq_right (hh i)
    exact Or.inl (he ▸ P.total_add x y)
  · push_neg at hh
    obtain ⟨i,hi⟩ := hh
    have he : move x y i = 0 := max_eq_left hi.le
    exact Or.inr (P.total_upper (fun j => by simpa only [he,zero_add] using h j i))

end Cells
end RenewableSelfRevision.Contract.Pool

