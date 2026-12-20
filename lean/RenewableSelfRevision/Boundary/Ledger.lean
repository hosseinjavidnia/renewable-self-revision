import RenewableSelfRevision.Boundary.Transfer

/-! A realized chronological word includes idle steps and all abort costs.
Incoming and converted output become available only after the current debit.
A positive linear functional prices a common conserved precursor. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Ledger

structure Move (I : Type*) where
  debit : I → ℝ
  input : I → ℝ
  made : I → ℝ
  waste : I → ℝ
  delay : ℝ
  cost_nn : 0 ≤ debit
  feed_nn : 0 ≤ input
  output_nn : 0 ≤ made
  loss_nn : 0 ≤ waste
  elapsed_nn : 0 ≤ delay

variable {I : Type*} (M b : I → ℝ) (a : Move I)

def post := b - a.debit + a.input + a.made - a.waste

def stock (b : I → ℝ) : List (Move I) → (I → ℝ)
  | [] => b
  | x :: r => stock (post b x) r

def valid := 0 ≤ b ∧ b ≤ M

def legal (M b : I → ℝ) : List (Move I) → Prop
  | [] => valid M b
  | x :: r => valid M b ∧ x.debit ≤ b ∧ legal M (post b x) r

variable (r : List (Move I))

def total (f : Move I → (I → ℝ)) := (r.map f).sum
def duration := (r.map Move.delay).sum

theorem balance :
    stock b r = b + total r Move.input + total r Move.made -
      total r Move.debit - total r Move.waste := by
  induction r generalizing b with
  | nil => simp [stock,total]
  | cons x r ih =>
    rw [stock,ih]
    simp only [total,List.map_cons,List.sum_cons,post]
    abel

theorem append (s : List (Move I)) :
    legal M b (r ++ s) ↔ legal M b r ∧ legal M (stock b r) s := by
  induction r generalizing b with
  | nil =>
    rw [List.nil_append,legal,stock]
    exact ⟨fun h => ⟨by cases s <;> simp only [legal] at h <;> tauto,h⟩,And.right⟩
  | cons x r ih =>
    rw [List.cons_append,legal,legal,stock,ih]
    tauto

theorem elapsed_nn : 0 ≤ duration r := by
  refine List.sum_nonneg ?_
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  exact x.elapsed_nn

theorem final (h : legal M b r) : valid M (stock b r) := by
  have he := (append M b r []).mp (by simpa using h)
  exact he.2

theorem guarded {s : List (Move I)} (h : legal M b r)
    (hs : List.IsPrefix (s ++ [a]) r) : a.debit ≤ stock b s := by
  obtain ⟨t,rfl⟩ := hs
  rw [List.append_assoc] at h
  exact ((append M b s _).mp h).2.2.1

theorem prefix_bound {s : List (Move I)} {T : ℝ} (h : legal M b r)
    (ht : duration r ≤ T) (hs : List.IsPrefix s r) :
    legal M b s ∧ valid M (stock b s) ∧ duration s ≤ T := by
  obtain ⟨t,rfl⟩ := hs
  have hl := ((append M b s t).mp h).1
  refine ⟨hl,final M b s hl,le_trans ?_ ht⟩
  rw [duration,duration,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (elapsed_nn t)

theorem travel {s : List (Move I)} {T t : ℝ} (h : legal M b r)
    (ht : duration r ≤ T) (hu : T < t) (hd : t ≤ duration s) :
    ¬List.IsPrefix s r :=
  fun hs => hu.not_ge (hd.trans (prefix_bound M b r h ht hs).2.2)

variable (q : (I → ℝ) →ₗ[ℝ] ℝ)

def units (f : Move I → (I → ℝ)) := (r.map (fun x => q (f x))).sum

theorem valued (f : Move I → (I → ℝ)) : q (total r f) = units r q f := by
  induction r with
  | nil => simp [total,units]
  | cons x r ih =>
    simp only [units,total,List.map_cons,List.sum_cons,map_add] at ih ⊢
    rw [ih]

theorem priced :
    q (stock b r) + units r q Move.debit + units r q Move.waste =
      q b + units r q Move.input + units r q Move.made := by
  rw [balance]
  simp only [map_add,map_sub,valued]
  ring

/-- Deduct useful returned material once. A conversion drawing its input
from the same pool contributes only its irrecoverable actual loss. -/
theorem scarce {c : Move I → ℕ} {k : ℕ} {w U : ℝ} (hq : Monotone q)
    (hk : k ≤ (r.map c).sum) (hw : 0 ≤ w)
    (hc : ∀ x ∈ r, c x * w + q x.made ≤ q x.debit)
    (hu : units r q Move.input ≤ U) (hf : q b + U < k*w) : ¬legal M b r := by
  intro hl
  have hi := hq (final M b r hl).1
  rw [map_zero] at hi
  have hloss : 0 ≤ units r q Move.waste := by
    refine List.sum_nonneg ?_
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact (map_zero q).symm.le.trans (hq x.loss_nn)
  have he := List.sum_le_sum hc
  rw [List.sum_map_add] at he
  have ha : (r.map (fun x => (c x : ℝ) * w)).sum = ((r.map c).sum : ℝ)*w := by
    clear he hc hl hi hloss hk hu
    induction r with
    | nil => simp
    | cons x r ih => simp [add_mul,ih]
  rw [ha] at he
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hw
  change _ + units r q Move.made ≤ units r q Move.debit at he
  linarith [priced b r q]

/-- A measured conversion law in one conserved unit. The right side
records total exports, in-use material or losses assigned at these moves. -/
theorem conserved {out : Move I → ℝ}
    (h : ∀ x ∈ r, q x.debit + q x.waste = q x.made + out x) :
    q (stock b r) + (r.map out).sum = q b + units r q Move.input := by
  have he := List.map_congr_left h
  have hm := congrArg List.sum he
  rw [List.sum_map_add,List.sum_map_add] at hm
  change units r q Move.debit + units r q Move.waste =
    units r q Move.made + (r.map out).sum at hm
  linarith [priced b r q]

end RenewableSelfRevision.Boundary.Ledger
