import RenewableSelfRevision.Supply.Typed

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Set Real
open scoped Classical
variable {b u q v l B V : ℝ}

def traceSlot (b u v q : ℝ) := b*(1-q)+(1-u)*b+u*v*q
def disc (b u v q : ℝ) := traceSlot b u v q ^ 2 - 4*b^2*(1-q)*(1-u)

theorem one_quad (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) :
    one_factor b u v q = (traceSlot b u v q + √(disc b u v q))/2 := by
  obtain ⟨a,ha,h0,h1⟩ := one_vector hb hu hq hv
  unfold coeffWeight at h1
  let R := one_factor b u v q
  let x := R-b*(1-q)
  let y := R-((1-u)*b+u*v*q)
  have he : x*a false = b*q*a true := by unfold x R; linarith
  have hf : y*a true = u*v*(1-q)*a false := by unfold y R; linarith
  have hx : 0 < x := pos_of_mul_pos_left (he.symm ▸ mul_pos (mul_pos hb hq.1) (ha _)) (ha _).le
  have hy : 0 < y := pos_of_mul_pos_left (hf.symm ▸ mul_pos
    (mul_pos (mul_pos hu.1 (hb.trans hv)) (sub_pos.mpr hq.2)) (ha _)) (ha _).le
  have hxy : x*y=b*q*(u*v*(1-q)) := by
    apply mul_right_cancel₀ (mul_pos (ha false) (ha true)).ne'
    rw [mul_mul_mul_comm x y,he,hf]
    ring
  have hd : disc b u v q = (x+y)^2 := by
    unfold disc traceSlot
    unfold x y R at *
    linarith only [hxy]
  rw [hd,sqrt_sq (add_pos hx hy).le]
  unfold traceSlot x y R
  ring

theorem one_bounds (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) (hl : (2*l-traceSlot b u v q)^2 < disc b u v q)
    (hB : disc b u v q < (2*B-traceSlot b u v q)^2) (hB' : traceSlot b u v q < 2*B) :
    l < one_factor b u v q ∧ one_factor b u v q < B := by
  rw [one_quad hb hu hq hv]
  have h1 := (Real.sqrt_lt_sqrt (sq_nonneg _) hl)
  rw [sqrt_sq_eq_abs] at h1
  have h2 := Real.sqrt_lt_sqrt ((sq_nonneg _).trans hl.le) hB
  rw [sqrt_sq (sub_nonneg.mpr hB'.le)] at h2
  exact ⟨by linarith [le_abs_self (2*l-traceSlot b u v q)],by linarith⟩

theorem one_increasing (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : b < v) (hb' : b ≤ B) (hv' : v ≤ V) :
    one_factor b u v q ≤ one_factor B u V q := by
  apply Supply.monotone (fun i j => (one_positive hb hu hv hq i j).le)
  intro i j
  have h1 := sub_pos.mpr hu.2
  have h2 := sub_pos.mpr hq.2
  have h3 := hu.1
  have h4 := hq.1
  cases i <;> cases j <;> simp only [one,of_apply,if_true,Bool.false_eq_true,if_false] <;> gcongr

theorem middle_formula (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hv : 0 < v) :
    bid b u q v (center b u q v) = (√((1-u)*b*(1-q)) + √(u*v*q))^2 := by
  have ha : 0 < birth b u q := mul_pos (mul_pos (sub_pos.mpr hu.2) hb) hq.1
  have hd : 0 < debit u q v := mul_pos (mul_pos hu.1 hv) (sub_pos.mpr hq.2)
  have hc : 0 < center b u q v := sqrt_pos.mpr (div_pos hd ha)
  have he := center_eq hb hu hq hv
  have hf : debit u q v / center b u q v = birth b u q * center b u q v :=
    (div_eq_iff hc.ne').mpr (by rw [he]; ring)
  have hg : birth b u q * center b u q v = √((1-u)*b*(1-q)) * √(u*v*q) := by
    rw [←sqrt_mul (mul_pos (mul_pos (sub_pos.mpr hu.2) hb) (sub_pos.mpr hq.2)).le,
      eq_comm,Real.sqrt_eq_iff_mul_self_eq (mul_nonneg
        (mul_pos (mul_pos (sub_pos.mpr hu.2) hb) (sub_pos.mpr hq.2)).le
        (mul_pos (mul_pos hu.1 hv) hq.1).le) (mul_pos ha hc).le]
    rw [←sq,mul_pow,show birth b u q^2 * center b u q v^2 =
      birth b u q * debit u q v by rw [he]; ring]
    unfold birth debit
    ring
  rw [bid,hf,hg,rest,add_sq,sq_sqrt (mul_pos (mul_pos (sub_pos.mpr hu.2) hb)
    (sub_pos.mpr hq.2)).le,sq_sqrt (mul_pos (mul_pos hu.1 hv) hq.1).le]
  ring

end RenewableSelfRevision.Supply
