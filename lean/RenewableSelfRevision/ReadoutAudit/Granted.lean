import RenewableSelfRevision.Ensemble.Policies

open Set Real Finset RenewableSelfRevision.Hardware.Bearing RenewableSelfRevision.Ensemble
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

/- Only two joint masses are required on a reached history. m is service and
r is service with a filled pocket after that demand. Opening decisions precede
the unobserved, independent late receipt. The actual apparatus may waste it. -/
def Grant (b u v q : ℝ) (x : Bool) (m r : ℝ) : Prop :=
  if x then
    ∃ a : ℝ, a ≤ u ∧ m ≤ (1-a)*b+a*v ∧ r ≤ (1-a)*b+a*v*q
  else
    m ≤ b ∧ r ≤ b*q

variable {b u v q a s t m r : ℝ}

theorem opening (x : Bool) (hq : 0 ≤ q) (ha : a ≤ u)
    (hs : s ≤ (1-a)*b) (ht : t ≤ a*v)
    (empty : x = false → a = 0)
    (current : m ≤ s+t)
    (next : r ≤ (if x then s else s*q) + t*q) :
    Grant b u v q x m r := by
  cases x
  · have := empty rfl
    subst a
    simp at hs ht next
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hs hq,
      mul_nonpos_of_nonpos_of_nonneg ht hq]⟩
  refine ⟨a,ha,current.trans (add_le_add hs ht),?_⟩
  exact next.trans (add_le_add hs (mul_le_mul_of_nonneg_right ht hq))

theorem price_grant (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hv : b ≤ v)
    (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) {x : Bool} (hr : Grant b u v q x m r) :
    let V := runs b u v q n
    m*V false + r*(V true-V false) ≤ runs b u v q (n+1) x := by
  intro V
  have he : span b v V := reserve_span hb hu hv hq _
  have hh := sub_nonneg.mpr he.2.1
  obtain ⟨h0,h1⟩ := advance (b:=b) (u:=u) (v:=v) (q:=q) n
  cases x
  · rw [h0]
    change _ ≤ b * mean q V
    unfold mean
    linarith [mul_le_mul_of_nonneg_right hr.1 he.1, mul_le_mul_of_nonneg_right hr.2 hh]
  obtain ⟨a,ha,hs,ht⟩ := hr
  have hk := mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr (payment he (hb.trans hv) hq).2.2)
  rw [h1]
  change _ ≤ (1-u)*b*V true + u*v*mean q V
  unfold mean at hk ⊢
  linarith only [hk,mul_le_mul_of_nonneg_right hs he.1,mul_le_mul_of_nonneg_right ht hh]

variable {Y : Type*} [Fintype Y]

theorem next_bound (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hv : b ≤ v)
    (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) {x : Bool}
    (p : Y → ℝ) (f : Y → Bool) (L : Y → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hg : Grant b u v q x (∑ i, p i) (∑ i, if f i then p i else 0))
    (h : ∀ i, L i ≤ runs b u v q n (f i)) :
    ∑ i, p i * L i ≤ runs b u v q (n+1) x := by
  refine le_trans ?_ (price_grant hb hu hv hq n hg)
  dsimp only
  rw [sum_mul,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (h i) (hn i)).trans ?_
  cases f i <;> simp
  linarith

/-- History may include the whole past and the remaining horizon.
Only positive-mass children need an assigned physical successor. -/
theorem policy {H : Type*} (P : ℕ → H → ℝ) (stock : H → Bool)
    (p : ℕ → H → Y → ℝ) (next : ℕ → H → Y → H)
    (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) (hv : b ≤ v) (hq : q ∈ Icc (0:ℝ) 1)
    (h0 : ∀ i, P 0 i ≤ 1) (hn : ∀ n i j, 0 ≤ p n i j)
    (hg : ∀ n i, Grant b u v q (stock i) (∑ j, p n i j)
      (∑ j, if stock (next n i j) then p n i j else 0))
    (path : ∀ n i, P (n+1) i ≤ ∑ j, p n i j * P n (next n i j))
    (n : ℕ) (i : H) :
    P n i ≤ runs b u v q n (stock i) := by
  induction n generalizing i with
  | zero => exact h0 i
  | succ n ih =>
    exact (path n i).trans (next_bound hb hu hv hq n (p n i)
      (fun j => stock (next n i j)) _ (hn n i) (hg n i) (fun _ => ih _))

/-- The extra requirement of domination at *every* nonnegative value
vector can be false when an apparatus discards the next pellet. -/
def discard : ℕ → Bool → ℝ
  | 0, _ => 1
  | n+1, x => (if x then 0.1 else 0.4) * discard n false

theorem failure :
    (∀ n i, discard n i ≤ runs 0.4 0.5 0.8 0.5 n i) ∧
    ¬ Allowed discard id 0.4 0.5 0.8 0.5 := by
  constructor
  · intro n i
    exact policy discard id (fun _ x (_:Unit) => if x then 0.1 else 0.4)
      (fun _ _ _ => false) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => le_rfl) (by intro n x j; cases x <;> norm_num)
      (by intro n x; cases x
          · norm_num [Grant]
          · simp [Grant]; exact ⟨0.5,by norm_num⟩)
      (by intro n x; simp [discard]) n i
  intro h
  have he := h.2 1 false (discard 1) (fun i => by cases i <;> norm_num [discard])
    (fun _ => le_rfl)
  norm_num [discard,mean] at he

end RenewableSelfRevision.ReadoutAudit
