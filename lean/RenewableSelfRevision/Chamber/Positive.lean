import RenewableSelfRevision.Chamber.Resolve

/-! A finite generator can make any finite positive transition path
in each positive open time window. The equivalence concerns support,
with no reliability claim. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Finset Matrix Counting Predictor Renewal Filter Topology
open scoped Matrix.Norms.Operator
variable {X : Type} [Fintype X] (P Q : Matrix X X ℝ) (i j : X)

theorem power_path (h : Subkernel P) :
    (∃ n : ℕ, 0 < (P^n) i j) ↔ follows P i j := by
  let f (k : X) : ℝ := if k = j then 1 else 0
  have hn : ∀ k, 0 ≤ f k := by intro k; unfold f; split <;> simp
  have he (n : ℕ) (k) : (P^n) k j = Hit.flux P f n k := by
    induction n generalizing k with
    | zero => rw [pow_zero,Matrix.one_apply]; rfl
    | succ n ih => rw [pow_succ',Matrix.mul_apply,Hit.flux]; simp_rw [ih]
  simp_rw [he]
  rw [flux_path h.nn hn]
  constructor
  · rintro ⟨k,hk,hp⟩
    have hh : k = j := by by_contra hb; simp [f,hb] at hp
    rwa [hh] at hk
  intro hp
  exact ⟨j,hp,by simp [f]⟩

omit [Fintype X] in
theorem uniform_path {a : ℝ} (ha : 0 < a) :
    follows (Predictor.Step Q a) i j ↔ follows Q i j := by
  have e (x y : X) (h : x ≠ y) :
      0 < Predictor.Step Q a x y ↔ 0 < Q x y := by
    simp [Predictor.Step,h,mul_pos_iff_of_pos_left (inv_pos.mpr ha)]
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | @tail x y _ hs ih =>
      by_cases h : x = y
      · rwa [← h]
      exact Relation.ReflTransGen.tail ih ((e x y h).mp hs)
  intro hp
  induction hp with
  | refl => exact .refl
  | @tail x y _ hs ih =>
    by_cases h : x = y
    · rwa [← h]
    exact Relation.ReflTransGen.tail ih ((e x y h).mpr hs)

theorem flow_path {t : ℝ} (h : Killed Q) (ht : 0 < t) :
    0 < flow Q t i j ↔ follows Q i j := by
  let a := ‖Q‖ + 1
  have ha : 0 < a := by unfold a; positivity
  have hu := h.uniform ha (fun x => (diagonal_le Q x).trans (lt_add_one _).le)
  let c : Matrix X X ℝ →+ ℝ := {
    toFun := fun M => M i j
    map_zero' := rfl
    map_add' := by intros; rfl }
  have hc : Continuous c := by change Continuous (fun M : Matrix X X ℝ => M i j); fun_prop
  have hs : HasSum (fun n => poisson (a*t) n * (Predictor.Step Q a ^ n) i j)
      (flow Q t i j) := (uniformization Q ha t).map c hc
  rw [← uniform_path Q i j ha,← power_path _ _ _ hu]
  constructor
  · intro hp
    by_contra hb
    have hz (n : ℕ) : (Predictor.Step Q a ^ n) i j = 0 :=
      (((hu.pow n).nn i j).eq_of_not_lt (fun he => hb ⟨n,he⟩)).symm
    rw [← hs.tsum_eq] at hp
    simp [hz] at hp
  rintro ⟨n,hp⟩
  have hh : 0 < poisson (a*t) n := by
    unfold poisson
    positivity
  rw [← hs.tsum_eq]
  exact (mul_pos hh hp).trans_le (hs.summable.le_tsum n fun m _ =>
    mul_nonneg (poisson_nn (mul_pos ha ht).le m) ((hu.pow m).nn i j))

end RenewableSelfRevision.Chamber
