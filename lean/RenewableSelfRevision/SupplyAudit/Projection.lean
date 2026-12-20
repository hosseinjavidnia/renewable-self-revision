import RenewableSelfRevision.Supply.Menu

/-! Forgetting the bin levels after a fixed row selection. Split
outcomes of an offer share its mass allowance. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Projection
open Finset Real Entry Entry.Graph
open scoped Classical
variable {T F I E : Type*} [Fintype F] [Fintype E]
  (G : Graph T F) (H : Graph I E) (label : F → E)

def pool (y : F → ℝ) (e : E) := ∑ f, if label f = e then y f else 0

def splitRow (i : T) (e : E) :=
  ∑ f, if G.src f = i ∧ label f = e then G.p f else 0

omit [Fintype E] in
theorem pool_nn {y : F → ℝ} (hy : ∀ f, 0 ≤ y f) (e : E) : 0 ≤ pool label y e :=
  sum_nonneg fun f _ => by split <;> simp [hy]

omit [Fintype E] in
theorem pool_pos {y : F → ℝ} (hy : ∀ f, 0 ≤ y f) (f : F) (hp : 0 < y f) :
    0 < pool label y (label f) := by
  refine sum_pos' (fun g _ => ?_) ⟨f,mem_univ _,?_⟩
  · split <;> simp [hy]
  · simpa

theorem reweight (i : T) (j : I)
    (h : ∀ e, splitRow G label i e ≤ if H.src e = j then H.p e else 0)
    (q : E → ℝ) (hq : ∀ e, 0 ≤ q e) :
    G.out (fun f => G.p f * (q (label f) / H.p (label f))) i ≤ H.out q j := by
  let u := fun f => if G.src f = i then G.p f else 0
  let r := fun e => q e / H.p e
  have he : G.out (fun f => G.p f * (q (label f) / H.p (label f))) i =
      ∑ e, splitRow G label i e * r e := by
    simpa [splitRow,r,u,out,ite_mul,ite_and,and_comm] using
      (collect u label r).symm
  rw [he]
  refine sum_le_sum fun e _ => (mul_le_mul_of_nonneg_right (h e)
    (div_nonneg (hq e) (H.pos e).le)).trans_eq ?_
  split
  · exact mul_div_cancel₀ _ (H.pos e).ne'
  · exact zero_mul _

variable [Fintype T] [Fintype I]

theorem entropy_le (choice : T → I)
    (h : ∀ i e, splitRow G label i e ≤ if H.src e = choice i then H.p e else 0)
    {y : F → ℝ} (hy : ∀ f, 0 ≤ y f) :
    G.entropy y ≤ H.entropy (pool label y) := by
  let x := pool label y
  let q := H.prob x
  let w := fun f => G.p f * (q (label f) / H.p (label f))
  have hx := pool_nn label hy
  have hq := H.prob_nn x hx
  have hs (f : F) (hp : 0 < y f) : 0 < q (label f) :=
    (H.prob_pos x hx _).mpr (pool_pos label hy f hp)
  have hw (f : F) : 0 ≤ w f := mul_nonneg (G.pos f).le
    (div_nonneg (hq _) (H.pos _).le)
  have hp (f : F) (hf : 0 < y f) : 0 < w f :=
    mul_pos (G.pos f) (div_pos (hs f hf) (H.pos _))
  have hr (i : T) : G.out w i ≤ 1 :=
    (reweight G H label i _ (h i) q hq).trans (H.substochastic x _)
  apply (log_cost hy hw hp hr).trans_eq
  rw [entropy,←H.objective_eq x hx,objective]
  have hc : ∑ e, x e * H.score x e = ∑ f, y f * H.score x (label f) := collect y label (H.score x)
  rw [hc]
  refine sum_congr rfl fun f _ => ?_
  rcases (hy f).eq_or_lt with hz|hh
  · rw [←hz,zero_mul,zero_mul]
  have hu := hs f hh
  have ht := H.pos (label f)
  change y f * (log (G.p f) - log (G.p f * (q (label f) / H.p (label f)))) =
    y f * (log (H.p (label f)) - log (q (label f)))
  rw [log_mul (G.pos f).ne' (div_pos hu ht).ne',log_div hu.ne' ht.ne']
  ring

end RenewableSelfRevision.Supply.Projection
