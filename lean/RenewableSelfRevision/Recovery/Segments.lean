import RenewableSelfRevision.Recovery.Derivatives
import RenewableSelfRevision.Recovery.Selection
import RenewableSelfRevision.Response.Transaction
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Leaf
open RenewableSelfRevision.Response

theorem certificate {m : ℕ} (hm : 0 < m) (x : ℕ → Commit.V) (d : Commit.V)
    (hx : ∀ j < m, x (j+1) = x j + (m:ℝ)⁻¹ • d)
    (f : Commit.V → ℝ) (q r : ℕ → ℝ)
    (err : ∀ j < m, |q j-r j| ≤ ε*‖d‖)
    (lip : ∀ j < m, FixedSlope f (x j) ((m:ℝ)⁻¹ • d) (r j/m) C) :
    |f (x m)-f (x 0)-(∑ j ∈ Finset.range m, q j)/m| ≤ C*‖d‖^2/(2*m) + ε*‖d‖ := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  let k := C*((m:ℝ)⁻¹*‖d‖)^2/2 + ε*‖d‖/m
  have hh (j : ℕ) (hj : j < m) :
      |f (x (j+1))-f (x j)-q j/m| ≤ k := by
    have hg := (lip j hj).value
    rw [←hx j hj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)] at hg
    have he := div_le_div_of_nonneg_right (err j hj) hn.le
    rw [←show |(q j-r j)/m| = |q j-r j|/m by rw [abs_div,abs_of_pos hn]] at he
    rw [show f (x (j+1))-f (x j)-q j/m =
      f (x (j+1))-f (x j)-r j/m-(q j-r j)/m by ring]
    exact (abs_sub ..).trans (add_le_add hg he)
  have he := (Finset.abs_sum_le_sum_abs (fun j => f (x (j+1))-f (x j)-q j/m)
    (Finset.range m)).trans (Finset.sum_le_sum (fun j hj => hh j (Finset.mem_range.mp hj)))
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun j => f (x j)),
    ←Finset.sum_div,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  exact he.trans_eq (by unfold k;field_simp)

theorem finite_parts (δ : ℝ) (hδ : 0 < δ) (L : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ ε : ℝ, ε < δ/4 → L*2^2/(2*(m:ℝ)) + ε*2 < δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (0:ℝ) (4*L/δ))
  have ha := (max_lt_iff.mp hm).1
  have hb := (div_lt_iff₀ hδ).mp (max_lt_iff.mp hm).2
  refine ⟨m,by exact_mod_cast ha,fun e he => ?_⟩
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right he ha]

end Leaf
end RenewableSelfRevision.Recovery
