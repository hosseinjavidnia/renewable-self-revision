import RenewableSelfRevision.Tenure.Slope

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation Formation.Prevalence Set
open scoped Classical
variable {S : Type*} (g : Greedy S) {q ξ D : ℝ}

def given : List Bool → Bool → S → ℝ
  | [] => 1
  | x::w => fun j => if j then
      ((1-g.u)*g.b) • given w true + g.u • g.P (given w x)
    else g.b • given w x

theorem bounded (hd : g.b ≤ D) (hp : ∀ i, g.P 1 i ≤ D)
    (w : List Bool) (j : Bool) :
    0 ≤ given g w j ∧ given g w j ≤ D^w.length • 1 := by
  have hh := g.hb.trans hd
  have hu := g.hu
  have h := g.hb
  have hx := sub_nonneg.mpr g.hu.2
  induction w generalizing j with
  | nil => simp [given]
  | cons x w ih =>
    have he := g.mono (ih x).1
    rw [map_zero] at he
    have hl := g.mono (ih x).2
    rw [map_smul] at hl
    have ha := mul_nonneg hx h
    cases j
    · simp only [given,Bool.false_eq_true,ite_false,List.length_cons,pow_succ']
      exact ⟨smul_nonneg h (ih x).1,fun i => by
        simpa [mul_assoc] using mul_le_mul hd ((ih x).2 i) (by exact (ih x).1 i) hh⟩
    simp only [given,ite_true,List.length_cons,pow_succ']
    refine ⟨add_nonneg (smul_nonneg ha (ih _).1) (smul_nonneg hu.1.le he),?_⟩
    intro i
    have h1 := mul_le_mul_of_nonneg_left ((ih true).2 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hl i) hu.1.le
    have h3 := mul_le_mul_of_nonneg_left (hp i) (mul_nonneg hu.1.le (pow_nonneg hh w.length))
    have h4 := mul_le_mul_of_nonneg_left hd (mul_nonneg hx (pow_nonneg hh w.length))
    simp only [Pi.smul_apply,Pi.one_apply,Pi.add_apply,smul_eq_mul] at *
    linarith

def average (q : ℝ) (F : List Bool → S → ℝ) (n : ℕ) (i : S) :=
  mix q (fun w => F w i) n

theorem average_linear (P : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (q : ℝ) (F : List Bool → S → ℝ) (n : ℕ) :
    average q (fun w => P (F w)) n = P (average q F n) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have he (J : List Bool → S → ℝ) :
        average q J (n+1) = (1-q) • average q (fun w => J (false::w)) n +
          q • average q (fun w => J (true::w)) n := rfl
    rw [he,he,map_add,map_smul,map_smul,ih,ih]

theorem average_sum (q a b : ℝ) (F J : List Bool → S → ℝ) (n : ℕ) :
    average q (fun w => a • F w + b • J w) n =
      a • average q F n + b • average q J n := by
  induction n generalizing F J with
  | zero => rfl
  | succ n ih =>
    have he (V : List Bool → S → ℝ) : average q V (n+1) =
        (1-q) • average q (fun w => V (false::w)) n + q • average q (fun w => V (true::w)) n := rfl
    rw [he,he,he,ih,ih]
    module

theorem averaged (q : ℝ) (n : ℕ) (j : Bool) :
    average q (fun w => given g w j) n = g.run q n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have he (V : List Bool → S → ℝ) : average q V (n+1) =
        (1-q) • average q (fun w => V (false::w)) n + q • average q (fun w => V (true::w)) n := rfl
    rw [he]
    cases j
    · have h (x : Bool) : average q (fun w => given g (x::w) false) n =
          g.b • g.run q n x := by
        simpa [given,ih] using average_sum q g.b 0
          (fun w => given g w x) (fun w => given g w x) n
      rw [h,h,Greedy.run,Greedy.next,Greedy.blend]
      module
    simp only [given,ite_true,average_sum,average_linear,ih,Greedy.run,Greedy.next,
      Greedy.blend,map_add,map_smul]
    module

end RenewableSelfRevision.Tenure
