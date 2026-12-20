import RenewableSelfRevision.Formation.Exit

open Real Set Finset Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Grip

/-- Read the sign history most recent first. Each conditional step has
lower mass L/2 from every retained history for both relative signs. -/
theorem branches {M : List Bool → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (h0 : 1 ≤ M []) (h : ∀ w b, L/2*M w ≤ M (b::w)) (w : List Bool) :
    (L/2)^w.length ≤ M w := by
  induction w with
  | nil => simpa
  | cons b w ih =>
    rw [List.length_cons,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (h w b)

def changes {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i, if w i then (1:ℝ) else 0

def complement (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨fun w i => !(w i),fun w i => !(w i),by simp [Function.LeftInverse],
    by simp [Function.RightInverse,Function.LeftInverse]⟩

theorem paired {n : ℕ} (w : Fin n → Bool) :
    changes w + changes (complement n w) = n := by
  rw [changes,changes,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, (1:ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [complement,Equiv.coe_fn_mk]
      by_cases hh : w i = true <;> simp [hh]
    _ = _ := by simp

/-- Two further changes are imposed after the n observed periods. The
argument works for every threshold at most half if both prescribed
relative signs have the uniform bound. -/
theorem lower {M : List Bool → ℝ} {L r : ℝ} (hl : 0 ≤ L)
    (h0 : 1 ≤ M []) (h : ∀ w b, L/2*M w ≤ M (b::w)) (hr : r ≤ 1/2) (n : ℕ) :
    ((L/2)^2/2)*L^n ≤ ∑ w : Fin n → Bool,
      if n*r ≤ changes w then M (true::true::List.ofFn w) else 0 := by
  let f := fun w : Fin n → Bool =>
    if n*r ≤ changes w then M (true::true::List.ofFn w) else 0
  have he (w : Fin n → Bool) :
      (L/2)^(n+2) ≤ M (true::true::List.ofFn w) := by
    simpa only [List.length_cons,List.length_ofFn] using
      branches hl h0 h (true::true::List.ofFn w)
  have hc : (∑ _ : Fin n → Bool, (L/2)^(n+2)) ≤
      ∑ w, (f w + f (complement n w)) := by
    refine sum_le_sum fun w _ => ?_
    have hp : (0:ℝ) ≤ (L/2)^(n+2) := by positivity
    have hu := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)
    simp only [f]
    split <;> split <;> linarith [he w,he (complement n w),paired w]
  rw [sum_add_distrib,Equiv.sum_comp] at hc
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_add,←mul_assoc,←mul_pow] at hc
  rw [show (2:ℝ)*(L/2)=L by ring] at hc
  change _ ≤ ∑ w, f w
  linarith

theorem retained {σ B D a t : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (ha : a ≤ B) (hd : a+t ≤ D) :
    a + σ*t ≤ B + (D-B)*σ := by
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hσ.2),
    mul_le_mul_of_nonneg_left hd hσ.1]

theorem active_bound {P : ℕ → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (h0 : P 0 ≤ 1) (h : ∀ j, P (j+1) ≤ R*P j) (n : ℕ) :
    P n ≤ R^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hr)

theorem upper {P : ℕ → ℝ} {R b : ℝ} (hb : 0 ≤ b) (hr : b < R)
    (h0 : P 0 ≤ 1) (h : ∀ j, P (j+1) ≤ R*P j) (n : ℕ) :
    P n + tail b P n ≤ (1+1/(R-b))*R^n := by
  have he (j : ℕ) := active_bound (hb.trans hr.le) h0 h j
  rw [add_mul]
  exact add_le_add (by simpa using he n)
    (first_exit one_pos hb hr (fun j => by simpa using he j) n)

end RenewableSelfRevision.Formation.Grip
