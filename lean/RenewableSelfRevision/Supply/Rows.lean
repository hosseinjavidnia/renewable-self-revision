import RenewableSelfRevision.Supply.Price

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E J : Type*} {G : Graph S E} {D : Set E} {l : E → ℝ} {a : ℝ} {x : E → ℝ}

def priced (G : Graph S E) (D : Set E) (l : E → ℝ) (e : E) :=
  if e ∈ D then G.p e * exp (l e) else 0

theorem priced_nn (G : Graph S E) (D : Set E) (l : E → ℝ) (e : E) :
    0 ≤ priced G D l e := by
  unfold priced
  split
  · exact (mul_pos (G.pos _) (exp_pos _)).le
  · exact le_rfl

theorem priced_log (G : Graph S E) (l : E → ℝ) {e : E} (he : e ∈ D) (ha : 0 < a) :
    log (priced G D l e / a) = log (G.p e) + l e - log a := by
  rw [priced,if_pos he,log_div (mul_pos (G.pos _) (exp_pos _)).ne' ha.ne',
    log_mul (G.pos _).ne' (exp_pos _).ne',log_exp]

variable [Fintype E] [Fintype S]

theorem row_upper (hx : x ∈ face D) (ha : 0 < a)
    (hu : ∀ i, G.out (priced G D l) i ≤ a) :
    G.entropy x + ∑ e, x e * l e ≤ log a := by
  let q := fun e => priced G D l e / a
  have he (e) (h : 0 < x e) : e ∈ D := by
    by_contra hn
    exact h.ne' (hx.2 e hn)
  have hr (i) : G.out q i ≤ 1 := by
    have hh : G.out q i = G.out (priced G D l) i / a := by
      rw [out,out,sum_div]
      exact sum_congr rfl fun e _ => by by_cases h : G.src e = i <;> simp [h,q]
    rw [hh]
    exact (div_le_one ha).mpr (hu _)
  have hs : ∀ e, 0 < x e → 0 < q e := by
    intro e h
    unfold q
    rw [priced,if_pos (he e h)]
    exact div_pos (mul_pos (G.pos _) (exp_pos _)) ha
  have hu' := log_cost hx.1.1 (fun e => div_nonneg (priced_nn G D l e) ha.le) hs hr
  refine (add_le_add_right hu' _).trans_eq ?_
  rw [←sum_add_distrib]
  calc
    _ = ∑ e, x e * log a := sum_congr rfl fun e _ => by
      rcases (hx.1.1 e).eq_or_lt with hz|hp
      · simp [←hz]
      rw [priced_log G l (he e hp) ha]
      ring
    _ = _ := by rw [←sum_mul,hx.1.2,one_mul]

theorem row_lower (i : S) (hi : 0 < G.out (priced G D l) i) :
    ∃ x ∈ face D, G.entropy x + ∑ e, x e * l e = log (G.out (priced G D l) i) := by
  let p := priced G D l
  let m := G.out p i
  let x (e) := if G.src e = i then p e / m else 0
  have hx (e) : 0 ≤ x e := by
    unfold x
    split
    · exact div_nonneg (priced_nn G D l e) hi.le
    · exact le_rfl
  have hx' (e) (h : e ∉ D) : x e = 0 := by simp [x,p,priced,h]
  have ht : ∑ e, x e = 1 := by
    rw [←div_self hi.ne']
    conv_rhs => lhs; unfold out
    rw [sum_div]
    exact sum_congr rfl fun e _ => by by_cases h : G.src e = i <;> simp [x,p,m,h]
  have ho : G.out x i = 1 := by
    rw [out,←ht]
    exact sum_congr rfl fun e _ => by by_cases h : G.src e = i <;> simp [x,h]
  refine ⟨x,⟨⟨hx,ht⟩,hx'⟩,?_⟩
  rw [entropy,←G.objective_eq x hx,objective,←sum_add_distrib]
  calc
    _ = ∑ e, x e * log m := sum_congr rfl fun e _ => by
      by_cases hz : x e = 0
      · simp [hz]
      have hd : e ∈ D := by by_contra hn; exact hz (hx' e hn)
      have he : G.src e = i := by by_contra hn; simp [x,hn] at hz
      have hq : G.prob x e = priced G D l e / m := by
        rw [prob,he,ho,div_one]
        exact if_pos he
      rw [score,hq,priced_log G l hd hi]
      change _ = _ * log (G.out (priced G D l) i)
      ring
    _ = _ := by rw [←sum_mul,ht,one_mul]

end RenewableSelfRevision.Supply
