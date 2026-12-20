import RenewableSelfRevision.Entry.Variational

/-! Conditional log mass has no term for randomising the public command. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph
open scoped Classical
variable {S E : Type*} [Fintype E] {G : Graph S E} {x y q : E → ℝ}

theorem divergence (hx : ∀ e, 0 ≤ x e) (hq : ∀ e, 0 ≤ q e)
    (hs : ∀ e, 0 < x e → 0 < q e) (e : E) :
    x e * (log (q e) - log (G.prob x e)) ≤ G.out x (G.src e) * q e - x e := by
  rcases (hx e).eq_or_lt with hz|hp
  · rw [←hz,zero_mul,sub_zero]
    exact mul_nonneg (G.out_nn x hx _) (hq _)
  have hh := hp.trans_le (G.le_out x hx e)
  have he := hs e hp
  have hr := (G.prob_pos x hx e).mpr hp
  rw [←log_div he.ne' hr.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos he hr)) hp.le).trans_eq ?_
  rw [mul_sub,mul_one,prob]
  field_simp

variable [Fintype S]

theorem scale_rows (G : Graph S E) (q : E → ℝ) (u : S → ℝ) :
    ∑ e, u (G.src e) * q e = ∑ i, u i * G.out q i := by
  simpa only [out,mul_comm] using (collect q G.src u).symm

theorem log_cost (hx : ∀ e, 0 ≤ x e) (hq : ∀ e, 0 ≤ q e)
    (hs : ∀ e, 0 < x e → 0 < q e) (hr : ∀ i, G.out q i ≤ 1) :
    G.entropy x ≤ ∑ e, x e * (log (G.p e) - log (q e)) := by
  have h := sum_le_sum (s:=univ) (fun e _ => divergence (G:=G) hx hq hs e)
  rw [sum_sub_distrib,scale_rows] at h
  have ht : ∑ i, G.out x i = ∑ e, x e := by
    simpa only [out,mul_one] using (collect x G.src (fun _ => 1))
  have hl : ∑ i, G.out x i * G.out q i ≤ ∑ e, x e := by
    rw [←ht]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (G.out_nn x hx i) (hr i)
  rw [entropy,←G.objective_eq x hx,objective]
  simp only [score,mul_sub,sum_sub_distrib] at *
  linarith

theorem no_bonus (hx : ∀ e, 0 ≤ x e) (hr : ∀ i, G.out G.p i ≤ 1) :
    G.entropy x ≤ 0 := by
  simpa using log_cost hx (fun e => (G.pos e).le) (fun e _ => G.pos e) hr

theorem mix_entropy (G : Graph S E) (hx : ∀ e, 0 ≤ x e) (hy : ∀ e, 0 ≤ y e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a * G.entropy x + b * G.entropy y ≤ G.entropy (a • x + b • y) := by
  rcases ha.eq_or_lt with h|ha
  · subst a
    simp at hab
    subst b
    simp
  rcases hb.eq_or_lt with h|hb
  · subst b
    simp at hab
    subst a
    simp
  let z := a • x + b • y
  have hz (e : E) : 0 ≤ z e := add_nonneg (mul_nonneg ha.le (hx _)) (mul_nonneg hb.le (hy _))
  have h1 := log_cost hx (G.prob_nn z hz)
    (fun e h => (G.prob_pos z hz e).mpr
      (add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (hy _)))) (G.substochastic z)
  have h2 := log_cost hy (G.prob_nn z hz)
    (fun e h => (G.prob_pos z hz e).mpr
      (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hx _)) (mul_pos hb h))) (G.substochastic z)
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha.le)
    (mul_le_mul_of_nonneg_left h2 hb.le)).trans_eq ?_
  change _ = G.entropy z
  rw [entropy,←G.objective_eq z hz,objective,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun e _ => by
    change _ = (a*x e + b*y e) * G.score z e
    rw [score]
    ring

end RenewableSelfRevision.Supply
