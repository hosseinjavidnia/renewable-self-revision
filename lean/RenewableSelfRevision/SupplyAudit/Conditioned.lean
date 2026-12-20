import RenewableSelfRevision.SupplyAudit.Tree

noncomputable section
namespace RenewableSelfRevision.Supply.Tree
open Finset Real Entry Entry.Graph
open scoped Classical
variable {I E W J : Type} [Fintype I] [Fintype E] [Fintype W]
  {H : Graph I E} {p : W → ℝ} {N : W → E → ℕ} {n : ℕ}

def posterior (p : W → ℝ) (N : W → E → ℕ) (n : ℕ) (e : E) :=
  (∑ w, p w * N w e) / ((∑ w, p w) * n)

theorem Paid.conditional (h : Paid H n W p N)
    (hn : 0 < n) (ha : 0 < ∑ w, p w)
    {D : Set E} (hs : ∀ w e, e ∉ D → N w e = 0) :
    posterior p N n ∈ face D ∧ log (∑ w, p w) ≤ n * H.entropy (posterior p N n) := by
  let a := ∑ w, p w
  have hh : 0 < a*n := mul_pos ha (by positivity)
  have hc (e : E) : ∑ w, p w * N w e = a*n*posterior p N n e :=
    (mul_div_cancel₀ _ hh.ne').symm
  have hx (e : E) : 0 ≤ posterior p N n e := div_nonneg
    (sum_nonneg fun w _ => mul_nonneg (h.pos w).le (by positivity)) hh.le
  refine ⟨⟨⟨hx,?_⟩,?_⟩,conditioned H p N n a _ h.pos rfl ha hx hc h.budget⟩
  · apply (mul_left_cancel₀ hh.ne')
    rw [mul_one,mul_sum]
    simp_rw [←hc]
    rw [sum_comm]
    simp only [←mul_sum,←Nat.cast_sum,h.length,←sum_mul,a]
  · intro e he
    simp [posterior,hs _ e he]

theorem Paid.endpoint (h : Paid H n W p N) (hn : 0 < n) (ha : 0 < ∑ w, p w)
    (g : E → J → ℝ) (B : J → ℝ)
    (hg : ∀ w j, -B j ≤ ∑ e, (N w e : ℝ) * g e j) (j : J) :
    -B j ≤ n * mean g (posterior p N n) j := by
  let a := ∑ w, p w
  have hh : 0 < a*n := mul_pos ha (by positivity)
  have hc (e : E) : ∑ w, p w * N w e = a*n*posterior p N n e :=
    (mul_div_cancel₀ _ hh.ne').symm
  have ht := sum_le_sum (s:=univ) fun w _ => mul_le_mul_of_nonneg_left (hg w j) (h.pos w).le
  apply le_of_mul_le_mul_left _ ha
  rw [←sum_mul] at ht
  refine ht.trans_eq ?_
  simp only [mean,mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [←sum_mul,hc]

variable [Fintype J]

/-- At every exponent strictly above the constrained optimum, there is
one price for the endpoint error, independent of the tree and duration. -/
theorem segment {g : E → J → ℝ} {D : Set E} {d : ℝ} {x : E → ℝ}
    (hx : x ∈ feasible g D) (hc : ∀ y ∈ feasible g D, H.entropy y < d)
    (B : J → ℝ) :
    ∃ C : ℝ, ∀ {W : Type} [Fintype W] {n : ℕ} {p : W → ℝ} {N : W → E → ℕ},
      Paid H n W p N → 0 < n → (∀ w e, e ∉ D → N w e = 0) →
      (∀ w j, -B j ≤ ∑ e, (N w e : ℝ) * g e j) →
      (∑ w, p w) ≤ exp (C+n*d) := by
  obtain ⟨v,hv,hu⟩ := separator hx hc
  refine ⟨∑ j, v j * B j,?_⟩
  intro W _ n p N h hn hs hg
  rcases (sum_nonneg (s:=univ) fun w _ => (h.pos w).le).eq_or_lt with hz|ha
  · exact hz.ge.trans (exp_pos _).le
  obtain ⟨hd,he⟩ := h.conditional hn ha hs
  have ht := hu _ hd
  rw [total_charge] at ht
  have hb : -(∑ j, v j * B j) ≤ (n:ℝ) * ∑ j, v j * mean g (posterior p N n) j := by
    rw [mul_sum,←sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm (n:ℝ),←mul_neg]
    exact mul_le_mul_of_nonneg_left (h.endpoint hn ha g B hg j) (hv j)
  exact (log_le_iff_le_exp ha).mp (by
    linarith only [he,hb,mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α:=ℝ) n)])

end RenewableSelfRevision.Supply.Tree
