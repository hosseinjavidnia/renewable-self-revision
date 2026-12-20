import RenewableSelfRevision.Forcing.Single

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

namespace Tail
variable {s r b p : ℝ}

def flip : Unit × Option Bool ≃ Unit × Option Bool where
  toFun x := ((),x.2.map (!·))
  invFun x := ((),x.2.map (!·))
  left_inv := by rintro ⟨_,_|x⟩ <;> simp
  right_inv := by rintro ⟨_,_|x⟩ <;> simp

def bill (b : ℝ) (_ : Unit) : Option Bool → ℝ
  | none => 0
  | some x => b*Opposed.flag () x

def row (r b p : ℝ) : Option Bool → ℝ
  | none => r*(1-p)
  | some x => r*p*Opposed.q b x

variable (hr : r ∈ Set.Ioc (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)

include hr hp in
theorem pos (b : ℝ) : ∀ x, 0 < row r b p x
  | none => mul_pos hr.1 (sub_pos.mpr hp.2)
  | some x => mul_pos (mul_pos hr.1 hp.1) (Opposed.positive _ x)

def block (b : ℝ) := one (row r b p) (pos hr hp b)

def same (b : ℝ) : Calibrated (block hr hp b) (block hr hp b) 1 (bill b) where
  rev := flip
  support i x := iff_of_true (pos hr hp b x) (pos hr hp b _)
  origin _ _ _ := rfl
  target _ _ _ := rfl
  positive := one_pos
  potential _ := 0
  ratio i x _hx := by
    cases x
    · change log (row r b p none / row r b p none) = 0/1 + 0 - 0
      rw [div_self (pos hr hp b none).ne',log_one]
      ring
    rename_i x
    change log (r*p*Opposed.q b x/(r*p*Opposed.q b (!x))) = b*Opposed.flag () x/1 + 0 - 0
    rw [mul_div_mul_left _ _ (mul_pos hr.1 hp.1).ne',Opposed.q,Opposed.q,Opposed.sign,
      div_div_div_cancel_right₀ (by positivity),←exp_sub,log_exp]
    ring

theorem swap (b : ℝ) : Swaps (same hr hp b).toMatch := by
  rintro i (_|x) _
  · rfl
  cases x <;> rfl

theorem probability (b : ℝ) : ∑ x, (block hr hp b).p () x = r := by
  simp only [block,one,Fintype.sum_option,Fintype.sum_bool,row,←mul_add,Opposed.total]
  ring

theorem exact_moments (b : ℝ) :
    (block hr hp b).localMean (bill b) () = p*price b ∧
    covariance (bill b) (bill b) () (block hr hp b).eigen.law =
      p*b^2-(p*price b)^2 := by
  obtain ⟨he,hv⟩ := moments (probability hr hp b) (bill b)
  have hz := hr.1
  have hh : (block hr hp b).localMean (bill b) () = p*price b := by
    rw [he,price,bias,←Opposed.difference]
    simp only [block,one,Fintype.sum_option,Fintype.sum_bool,row,bill,Opposed.flag,if_true,
      Bool.false_eq_true,if_false]
    field_simp
    ring
  refine ⟨hh,?_⟩
  rw [hv,hh]
  congr 1
  simp only [block,one,Fintype.sum_option,Fintype.sum_bool,row,bill,Opposed.flag,if_true,
    Bool.false_eq_true,if_false]
  field_simp
  linear_combination p*b^2*(Opposed.total b)

end Tail
end RenewableSelfRevision.Forcing
