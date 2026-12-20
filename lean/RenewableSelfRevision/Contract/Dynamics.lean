import RenewableSelfRevision.Perron.Bounded

/-! Stocks live in the closed nonnegative orthant with its sup norm.
All stock hypotheses are restricted to positive edges and nonnegative inputs. -/
noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

structure Model (Q : Law S A) (I : Type*) [Fintype I] where
  update : S → A → (I → ℝ) → (I → ℝ)
  guard : S → A → Set (I → ℝ)
  k : ℝ
  nn : 0 ≤ k
  strict : k < 1
  positive : ∀ i a, 0 < Q.p i a → ∀ x, 0 ≤ x → 0 ≤ update i a x
  mono : ∀ i a, 0 < Q.p i a → ∀ x y, 0 ≤ x → x ≤ y → update i a x ≤ update i a y
  contract : ∀ i a, 0 < Q.p i a → ∀ x y, 0 ≤ x → 0 ≤ y →
    dist (update i a x) (update i a y) ≤ k * dist x y
  closed : ∀ i a, 0 < Q.p i a → IsClosed (guard i a)
  upper : ∀ i a, 0 < Q.p i a → ∀ x y, 0 ≤ x → x ≤ y → x ∈ guard i a → y ∈ guard i a

namespace Model
variable (M : Model Q I) {i j : S} {a : A} {x y : I → ℝ} {w : List A} {B : ℝ}

def full (B : ℝ) : I → ℝ := fun _ => B

def step (B : ℝ) (i : S) (a : A) (x : I → ℝ) := M.update i a x ⊓ full B

def run (i : S) (x : I → ℝ) : List A → I → ℝ
  | [] => x
  | a::w => run (Q.dest i a) (M.update i a x) w

def actual (B : ℝ) (i : S) (x : I → ℝ) : List A → I → ℝ
  | [] => x
  | a::w => actual B (Q.dest i a) (M.step B i a x) w

def accepted (B : ℝ) (i : S) (x : I → ℝ) : List A → Prop
  | [] => True
  | a::w => 0 < Q.p i a ∧ x ∈ M.guard i a ∧
      accepted B (Q.dest i a) (M.step B i a x) w

theorem actual_append (B : ℝ) (i : S) (x : I → ℝ) (u v : List A) :
    M.actual B i x (u++v) = M.actual B (Q.last i u) (M.actual B i x u) v := by
  induction u generalizing i x with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,actual,ih,actual,last]

theorem run_append (i : S) (x : I → ℝ) (u v : List A) :
    M.run i x (u++v) = M.run (Q.last i u) (M.run i x u) v := by
  induction u generalizing i x with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,run,ih,run,last]

theorem join (B : ℝ) : Perron.StepLaw Q (M.accepted B) (M.actual B) := by
  intro i x u v
  induction u generalizing i x with
  | nil => simp [accepted,last,actual]
  | cons a u ih => rw [List.cons_append,accepted,ih,accepted,actual,last,and_assoc,and_assoc]

theorem legal (h : M.accepted B i x w) : Q.admissible i w := by
  induction w generalizing i x with
  | nil => exact trivial
  | cons _ _ ih => exact ⟨h.1,ih h.2.2⟩

omit [Fintype A] [Fintype I] in
theorem full_nn (hB : 0 ≤ B) : (0:I → ℝ) ≤ full B := fun _ => hB

theorem step_nn (hB : 0 ≤ B) (ha : 0 < Q.p i a) (hx : 0 ≤ x) :
    0 ≤ M.step B i a x := le_inf (M.positive _ _ ha _ hx) (full_nn hB)

theorem run_nn (hw : Q.admissible i w) (hx : 0 ≤ x) : 0 ≤ M.run i x w := by
  induction w generalizing i x with
  | nil => exact hx
  | cons _ _ ih => exact ih hw.2 (M.positive _ _ hw.1 _ hx)

theorem actual_bounds (hB : 0 ≤ B) (hw : Q.admissible i w) (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ M.actual B i x w ∧ M.actual B i x w ≤ M.run i y w := by
  induction w generalizing i x y with
  | nil => exact ⟨hx,hy⟩
  | cons a w ih =>
    exact ih hw.2 (M.step_nn hB hw.1 hx)
      (inf_le_of_left_le (M.mono i a hw.1 x y hx hy))

variable [Fintype S]

def C := Classical.choose (finite_bound (fun p : S × A => ‖M.update p.1 p.2 0‖))

theorem C_pos : 0 < M.C := (Classical.choose_spec
  (finite_bound (fun p : S × A => ‖M.update p.1 p.2 0‖))).1

theorem C_bound (i : S) (a : A) : ‖M.update i a 0‖ ≤ M.C :=
  (le_abs_self _).trans ((Classical.choose_spec
    (finite_bound (fun p : S × A => ‖M.update p.1 p.2 0‖))).2 (i,a))

def radius := M.C / (1 - M.k)
theorem radius_pos : 0 < M.radius := div_pos M.C_pos (sub_pos.mpr M.strict)
theorem radius_eq : M.k * M.radius + M.C = M.radius := by
  have he := sub_pos.mpr M.strict
  unfold radius
  field_simp
  ring

theorem image_bound (ha : 0 < Q.p i a) (hx : 0 ≤ x) :
    ‖M.update i a x‖ ≤ M.k * ‖x‖ + M.C := by
  have hh := M.contract i a ha x 0 hx le_rfl
  rw [dist_zero_right,dist_eq_norm] at hh
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (M.C_bound i a))

theorem stable {u : ℝ} (hu : M.radius ≤ u) (ha : 0 < Q.p i a)
    (hx : 0 ≤ x) (hb : ‖x‖ ≤ u) : ‖M.update i a x‖ ≤ u := by
  apply (M.image_bound ha hx).trans
  linarith [M.radius_eq,mul_le_mul_of_nonneg_left hb M.nn,
    mul_nonneg (sub_nonneg.mpr M.strict.le) (sub_nonneg.mpr hu)]

theorem run_stable {u : ℝ} (hu : M.radius ≤ u) (hw : Q.admissible i w)
    (hx : 0 ≤ x) (hb : ‖x‖ ≤ u) : ‖M.run i x w‖ ≤ u := by
  induction w generalizing i x with
  | nil => exact hb
  | cons _ _ ih => exact ih hw.2 (M.positive _ _ hw.1 _ hx) (M.stable hu hw.1 hx hb)

omit [Fintype S] in
theorem run_dist (hw : Q.admissible i w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (M.run i x w) (M.run i y w) ≤ M.k^w.length * dist x y := by
  induction w generalizing i x y with
  | nil => simp [run]
  | cons a w ih =>
    rw [run,run,List.length_cons,pow_succ,mul_assoc]
    exact (ih hw.2 (M.positive i a hw.1 x hx) (M.positive i a hw.1 y hy)).trans
      (mul_le_mul_of_nonneg_left (M.contract _ _ hw.1 _ _ hx hy) (pow_nonneg M.nn _))

theorem run_bound (hw : Q.admissible i w) (hx : 0 ≤ x) :
    ‖M.run i x w‖ ≤ M.k^w.length * ‖x‖ + M.radius := by
  have he := M.run_dist hw hx (show (0:I → ℝ) ≤ 0 from le_rfl)
  rw [dist_zero_right,dist_eq_norm] at he
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he
    (M.run_stable le_rfl hw le_rfl (by rw [norm_zero];exact M.radius_pos.le)))

end Model
end RenewableSelfRevision.Contract

