import RenewableSelfRevision.Supply.Squeeze

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set
open scoped Classical
variable {S : Type*} [DecidableEq S] (K J : Matrix S S ℝ) (b u q z : ℝ)

/-- Only a fully successful powered change with fresh compression is charged. -/
def slotPrice : Matrix (Bool × S) (Bool × S) ℝ :=
  of fun x y => slots K b u q x y -
    if x.1 ∧ y.1 then (1-z)*u*q*J x.2 y.2 else 0

def atFull (ν : S → ℝ) (x : Bool × S) := if x.1 then ν x.2 else 0

variable {K J b u q z} {ν : S → ℝ}

theorem slotPrice_nn (nn : NN K) (hn : NN J) (hs : NN (K-J)) (hb : 0 ≤ b)
    (hu : u ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    NN (slotPrice K J b u q z) := by
  intro i j
  rw [slotPrice,of_apply]
  split
  next h =>
    obtain ⟨hi,hj⟩ := h
    rw [slots,of_apply,if_pos hi,if_pos hj]
    apply sub_nonneg.mpr
    rw [mul_assoc (1-z),mul_assoc (1-z)]
    refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hu.1 hq.1) (hn i.2 j.2))
      (sub_le_self 1 hz)).trans ?_
    apply le_add_of_nonneg_of_le
    · split
      · exact mul_nonneg (sub_nonneg.mpr hu.2) hb
      · exact le_rfl
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hs i.2 j.2)) (mul_nonneg hu.1 hq.1)
  rw [sub_zero]
  exact slots_nn nn hb hu hq i j

theorem slot_active (hn : NN J) (hu : 0 ≤ u) (hq : q ∈ Icc (0:ℝ) 1) (hz : z ≤ 1) {x : Bool × S}
    (h : active (slotPrice K J b u q z) (atFull ν) x) : active K ν x.2 := by
  obtain ⟨a,ha,hh⟩ := h
  induction hh with
  | refl =>
    unfold atFull at ha
    split at ha
    · exact ⟨_,ha,.refl⟩
    exact False.elim (lt_irrefl _ ha)
  | @tail x y _ hh ih =>
    by_cases h : x.2=y.2
    · rwa [←h]
    have he : 0 < slots K b u q x y := by
      change 0 < slotPrice K J b u q z x y at hh
      rw [slotPrice,of_apply] at hh
      split at hh
      · exact lt_of_le_of_lt (mul_nonneg (mul_nonneg
          (mul_nonneg (sub_nonneg.mpr hz) hu) hq.1) (hn _ _)) (sub_pos.mp hh)
      simpa using hh
    rw [slots,of_apply] at he
    split at he
    · split at he
      · rw [zero_add] at he
        exact active_next ih (.single (pos_of_mul_pos_right he (mul_nonneg hu hq.1)))
      exact active_next ih (.single (pos_of_mul_pos_right he (mul_nonneg hu (sub_nonneg.mpr hq.2))))
    simp at he

variable [Fintype S]

theorem slotPrice_mul (K J : Matrix S S ℝ) (b u q z : ℝ) (F : Bool × S → ℝ)
    (i : S) (h : Bool) :
    (slotPrice K J b u q z *ᵥ F) (h,i) = (slots K b u q *ᵥ F) (h,i) -
      if h then (1-z)*u*q*(J *ᵥ fun j => F (true,j)) i else 0 := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,slotPrice]
  simp only [of_apply,sub_mul,sum_sub_distrib]
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  cases h <;> simp [mulVec,dotProduct,mul_sum,sub_mul,sum_sub_distrib,mul_assoc]

def coeffWeight (q : ℝ) (a : Bool → ℝ) := q*a true + (1-q)*a false
def penalty (q z : ℝ) (a : Bool → ℝ) := (1-z)*q*a true / coeffWeight q a

theorem penalty_mem (hq : q ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    {a : Bool → ℝ} (ha : ∀ i, 0 < a i) :
    0 < coeffWeight q a ∧ penalty q z a ∈ Ioc (0:ℝ) 1 := by
  have hh := mul_pos (sub_pos.mpr hq.2) (ha false)
  have he := mul_pos hq.1 (ha true)
  have hw : 0 < coeffWeight q a := add_pos he hh
  refine ⟨hw,div_pos (mul_pos (mul_pos (sub_pos.mpr hz.2) hq.1) (ha true)) hw,
    (div_le_one hw).mpr ?_⟩
  rw [mul_assoc]
  exact (mul_le_of_le_one_left he.le (sub_le_self _ hz.1.le)).trans
    (le_add_of_nonneg_right hh.le)

end RenewableSelfRevision.Supply
