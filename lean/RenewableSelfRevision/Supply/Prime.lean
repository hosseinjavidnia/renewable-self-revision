import RenewableSelfRevision.Supply.Cyclic

noncomputable section
namespace RenewableSelfRevision.Supply
open Matrix Sparse Filter Topology
open scoped Classical

def primed : Reset Bool Unit where
  N := of fun i j => if i && j then 1/2 else 0
  U := of fun i _ => if i then 1/2 else 0
  V := of fun _ j => if j then 0 else 1
  hn := by intro i j; cases i <;> cases j <;> norm_num
  hu := by intro i j; cases i <;> norm_num
  hv := by intro i j; cases j <;> norm_num

theorem no_excursion (k : ℕ) : primed.first k = 0 := by
  letI : DecidableEq Bool := fun i j => Classical.propDecidable (i = j)
  rw [Reset.first]
  have h : primed.V * primed.N = 0 := by
    ext i j; cases j <;> simp [primed,Matrix.mul_apply]
  cases k with
  | zero =>
    rw [pow_zero,Matrix.mul_one]
    ext i j; simp [primed,Matrix.mul_apply]
  | succ k => rw [pow_succ',←Matrix.mul_assoc,h,Matrix.zero_mul,Matrix.zero_mul]

def noReturn : Family Unit where
  S := fun _ => Bool
  chart := fun _ => primed
  kernel := fun _ => 0
  below := by intro M k i j; rw [no_excursion]
  fit := fun k => Eventually.of_forall fun _ => no_excursion k
  bound := by
    intro M
    apply sup primed.nn (v:=1) (fun _ => one_pos) zero_le_one
    intro i
    cases i <;> norm_num [Reset.matrix,primed,Matrix.mul_apply,mulVec,dotProduct]

theorem prime_needed : noReturn.d₁ = 0 ∧ 0 < noReturn.d₀ ∧ noReturn.rate = noReturn.d₀ := by
  have ha : noReturn.d₁ = 0 := by
    refine le_antisymm (csSup_le ⟨0,Or.inl rfl⟩ ?_) noReturn.d₁_nn
    rintro x (rfl|⟨hx,h⟩)
    · exact le_rfl
    obtain ⟨i,j,⟨k,hk⟩,_⟩ := noReturn.reset_cycle.mp ⟨_,inv_pos.mpr hx,h⟩
    simp [noReturn] at hk
  have hb : 0 < noReturn.d₀ := by
    apply lt_of_lt_of_le _ (noReturn.quiet_le 0)
    change 0 < rho primed.N
    exact (cycles primed.hn).mpr ⟨true,true,by norm_num [edge,primed],.refl⟩
  exact ⟨ha,hb,by rw [noReturn.formula,ha,max_eq_left hb.le]⟩

end RenewableSelfRevision.Supply
