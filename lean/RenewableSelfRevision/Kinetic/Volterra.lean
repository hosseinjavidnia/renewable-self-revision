import RenewableSelfRevision.Kinetic.Triangle

/-! Removing the uniformizing rate from both integral equations by
comparison with the constant identity propagator. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c t : ℝ} {Q R : ℝ → Mat S}

def shifted (d : Bool) (a b c : ℝ) (L : ℝ → Mat S) (x : ℝ) :=
  scale d a b c x • L x

def aux (d : Bool) (a b c : ℝ) (Q L : ℝ → Mat S) (x : ℝ) :=
  scale d a b c x • mix d (L x) (Q x + c • 1)

theorem shift_apply (d : Bool) (a b : ℝ) (hc : 0 < c) (Q L : ℝ → Mat S) :
    density d a b c Q L = aux d a b c Q L := by
  ext1 u
  have he : c • Step (Q u) c = Q u + c • 1 := by
    rw [Step,smul_add,smul_inv_smul₀ hc.ne',add_comm]
  unfold density aux stepSize
  rw [←he,mul_comm,←smul_smul]
  cases d
  · rw [mix,mix,if_neg (by decide),if_neg (by decide),smul_mul_assoc]
  rw [mix,mix,if_pos rfl,if_pos rfl,mul_smul_comm]

theorem identity (d : Bool) (a b c t : ℝ) :
    shifted d a b c (fun _ => (1:Mat S)) t =
      1 + ∫ u in start d a t..stop d b t,
        aux d a b c (fun _ => (0:Mat S)) (fun _ => 1) u := by
  have he (u) : aux d a b c (fun _ => (0:Mat S)) (fun _ => 1) u =
      stepSize d a b c u • (1:Mat S) := by
    cases d <;> simp [aux,mix,stepSize,smul_smul,mul_comm]
  simp_rw [he]
  have hi := (step_continuous d a b c).intervalIntegrable (μ:=volume) (start d a t) (stop d b t)
  have he' : (∫ u in start d a t..stop d b t, stepSize d a b c u • (1:Mat S)) =
      (∫ u in start d a t..stop d b t, stepSize d a b c u) • (1:Mat S) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1:Mat S)).intervalIntegral_comp_comm hi
  rw [he',mass,sub_smul,one_smul,add_sub_cancel,shifted]

theorem identity_integrable (d : Bool) (a b c x y : ℝ) :
    IntervalIntegrable (aux d a b c (fun _ => (0:Mat S)) (fun _ => 1)) volume x y :=
  ((scale_continuous _ _ _ _).smul continuous_const).intervalIntegrable _ _

theorem shift_cancel {L V : ℝ → Mat S} (hab : a ≤ b)
    (hp : IntervalIntegrable (aux true a b c Q L) volume a b)
    (hq : IntervalIntegrable (aux false a b c R V) volume a b)
    (hl : ∀ t ∈ Icc a b, shifted true a b c L t = 1 + ∫ u in a..t, aux true a b c Q L u)
    (hr : ∀ t ∈ Icc a b, shifted false a b c V t = 1 + ∫ u in t..b, aux false a b c R V u) :
    L b - V a = ∫ u in a..b, L u * (Q u - R u) * V u := by
  have he := cancel hab hp hq hl hr
  have hm (u : ℝ) :
      aux true a b c Q L u * shifted false a b c V u -
        shifted true a b c L u * aux false a b c R V u =
      exp (c*(b-a)) • (L u * (Q u - R u) * V u) := by
    have hs : scale true a b c u * scale false a b c u = exp (c*(b-a)) := by
      change exp (c*(u-a)) * exp (c*(b-u)) = _
      rw [←exp_add]
      congr 1
      ring
    simp only [aux,shifted,mix,Bool.false_eq_true,↓reduceIte,smul_mul_assoc,mul_smul_comm,
      smul_smul,show scale false a b c u * scale true a b c u = _ from (mul_comm _ _).trans hs,←smul_sub]
    rw [←mul_assoc (L u),←sub_mul,←mul_sub,add_sub_add_right_eq_sub]
  simp_rw [hm] at he
  rw [intervalIntegral.integral_smul] at he
  apply smul_right_injective (Mat S) (exp_pos (c*(b-a))).ne'
  dsimp only
  rw [smul_sub]
  exact he

variable (hab : a ≤ b) (h : Bounded Q c)

theorem shifted_eq (d : Bool) (ht : t ∈ Icc a b) :
    shifted d a b c (solution d hab h) t = 1 +
      ∫ u in start d a t..stop d b t, aux d a b c Q (solution d hab h) u := by
  rw [←shift_apply d a b h.pos]
  exact equation d hab h ht

theorem shifted_int (d : Bool) (x y : ℝ) :
    IntervalIntegrable (aux d a b c Q (solution d hab h)) volume x y := by
  rw [←shift_apply d a b h.pos]
  exact density_integrable d _ _ h (solution d hab h).continuous _ _

theorem forward (ht : t ∈ Icc a b) :
    solution true hab h t = 1 + ∫ u in a..t, solution true hab h u * Q u := by
  have hi : IntervalIntegrable (aux true a t c Q (solution true hab h)) volume a t :=
    shifted_int hab h true a t
  have he := shift_cancel (V:=fun _ => 1) ht.1 hi (identity_integrable false _ _ _ _ _)
    (fun u hu => shifted_eq hab h true (show u ∈ Icc a b from ⟨hu.1,hu.2.trans ht.2⟩))
    (fun u _ => identity false _ _ _ u)
  simp only [sub_zero,mul_one] at he
  exact sub_eq_iff_eq_add'.mp he

theorem backward (ht : t ∈ Icc a b) :
    solution false hab h t = 1 + ∫ u in t..b, Q u * solution false hab h u := by
  have hi : IntervalIntegrable (aux false t b c Q (solution false hab h)) volume t b :=
    shifted_int hab h false t b
  have he := shift_cancel (L:=fun _ => 1) ht.2 (identity_integrable true _ _ _ _ _) hi
    (fun u _ => identity true _ _ _ u)
    (fun u hu => shifted_eq hab h false (show u ∈ Icc a b from ⟨ht.1.trans hu.1,hu.2⟩))
  simp only [zero_sub,one_mul,neg_mul,intervalIntegral.integral_neg] at he
  rw [←neg_sub,neg_inj] at he
  exact sub_eq_iff_eq_add'.mp he

end RenewableSelfRevision.Kinetic
