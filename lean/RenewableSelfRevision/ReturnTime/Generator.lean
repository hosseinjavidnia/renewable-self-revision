import RenewableSelfRevision.ReturnTime.Balance
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*}

structure Rates (S : Type*) where
  q : Rows S
  positive : ∀ i, 0 < ∑' j, q i j
  finite : ∀ i, (∑' j, q i j) < ⊤
  links : ∀ i j, Relation.ReflTransGen (fun x y => 0 < q x y) i j

namespace Rates
variable (R : Rates S)
def time (i : S) := (∑' j, R.q i j)⁻¹

theorem finite_time (i : S) : R.time i < ⊤ := ENNReal.inv_lt_top.mpr (R.positive i)
theorem nonzero (i : S) : 0 < R.time i := ENNReal.inv_pos.mpr (R.finite i).ne

def embedded : Chain S where
  K := fun i j => R.time i * R.q i j
  rows := fun i => by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.inv_mul_cancel (R.positive i).ne' (R.finite i).ne
  links := fun i j => (R.links i j).mono (fun x _ h => ENNReal.mul_pos (R.nonzero x).ne' h.ne')

theorem map (v : Mass S) (i : S) :
    act R.embedded.K v i = R.time i * act R.q v i := by
  simp only [embedded,act,dot,mul_assoc,ENNReal.tsum_mul_left]

/-- The nonnegative version of the generator inequality avoids subtracting
infinite sums, and includes every rate that leaves the state unchanged. -/
def normalized (F : Finset S) (v : Mass S) (b e : ℝ≥0∞)
    (hf : ∀ i, v i < ⊤) (hb : b < ⊤) (hp : 0 < e) (ht : e < ⊤)
    (hd : ∀ i, e + act R.q v i ≤
      (∑' j, R.q i j)*v i + if i ∈ F then b else 0) : Drift R.embedded R.time where
  positive := R.nonzero
  F := F
  v := fun i => e⁻¹*v i
  b := ∑ i ∈ F, e⁻¹*(R.time i * b)
  finite := fun i => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hp) (hf i)
  charge := ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hp) (ENNReal.mul_lt_top (R.finite_time i) hb)
  step := by
    intro i
    have hh := mul_le_mul' (le_refl e⁻¹) (mul_le_mul' (le_refl (R.time i)) (hd i))
    have he : R.time i * (∑' j, R.q i j) = 1 :=
      ENNReal.inv_mul_cancel (R.positive i).ne' (R.finite i).ne
    rw [mul_add,mul_add,mul_left_comm _ _ e,ENNReal.inv_mul_cancel hp.ne' ht.ne,mul_one,
      mul_add,mul_add,←mul_assoc (R.time i) (∑' j, R.q i j),he,one_mul] at hh
    rw [act_mul,R.map]
    apply hh.trans
    apply add_le_add_left
    split_ifs with h
    · exact Finset.single_le_sum (f:=fun i => e⁻¹*(R.time i * b)) (fun _ _ => zero_le _) h
    simp

end Rates
end RenewableSelfRevision.ReturnTime
