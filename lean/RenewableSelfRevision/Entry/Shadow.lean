import RenewableSelfRevision.Entry.Flow
import RenewableSelfRevision.Perron.Tilt

/-! The local irreducible weighted block and its attaining stationary
edge flow, with the original distinct edges as alphabet. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov Perron
open scoped Topology Classical
variable {S E : Type*} (G : Graph S E) (l : E → ℝ)

structure Irreducible : Prop where
  live : ∀ i, ∃ e, G.src e = i
  reach : ∀ i j, G.reaches i j

theorem steps (i j : S) (h : G.reaches i j) :
    Relation.ReflTransGen (fun i j => ∃ e, G.src e = i ∧ G.dst e = j) i j := by
  obtain ⟨w,hw,hj⟩ := h
  subst j
  induction w generalizing i with
  | nil => exact .refl
  | cons e v ih => exact .head ⟨e,hw.1,rfl⟩ (ih _ hw.2)

variable [Fintype E] (h : G.Irreducible)

def block : Block S E where
  dest := fun _ e => G.dst e
  p := fun i e => if G.src e = i then G.p e * exp (l e) else 0
  nn := fun _ e => by split; exact (mul_pos (G.pos e) (exp_pos _)).le; exact le_rfl
  live := by
    intro i
    obtain ⟨e,he⟩ := h.live i
    exact ⟨e,by rw [if_pos he]; exact mul_pos (G.pos e) (exp_pos _)⟩
  reach := by
    intro i j
    apply Relation.ReflTransGen.mono _ (G.steps i j (h.reach i j))
    rintro u v ⟨e,he,hd⟩
    exact ⟨e,by rw [if_pos he]; exact mul_pos (G.pos e) (exp_pos _),hd⟩

variable [Fintype S] [Nonempty S]

abbrev shadow := (G.block l h).eigen.law
def q (e : E) := (G.shadow l h).p (G.src e) e
def edgeFlow (o : S) (e : E) := (G.shadow l h).weight o (G.src e) * G.q l h e

theorem q_positive (e : E) : 0 < G.q l h e := by
  apply ((G.block l h).eigen.q_pos _ _).mpr
  simp [block,mul_pos (G.pos e) (exp_pos _)]

theorem row (i : S) (e : E) :
    (G.shadow l h).p i e = if G.src e = i then G.q l h e else 0 := by
  by_cases he : G.src e = i
  · rw [if_pos he,q,he]
  · change (G.block l h).eigen.q i e = _
    rw [if_neg he,Block.Eigen.q]
    have hz : (G.block l h).p i e = 0 := by simp [block,he]
    rw [hz,zero_mul,zero_div]

theorem stochastic (i : S) : G.out (G.q l h) i = 1 := by
  have hh := (G.shadow l h).total i
  simp_rw [G.row l h] at hh
  exact hh

theorem row_scale (u : S → ℝ) (i : S) :
    G.out (fun e => u (G.src e) * G.q l h e) i = u i := by
  calc
    _ = u i * G.out (G.q l h) i := by
      rw [out,out,mul_sum]
      exact sum_congr rfl fun e _ => by by_cases he : G.src e=i <;> simp [he]
    _ = _ := by rw [stochastic,mul_one]

theorem scale_total (u : S → ℝ) :
    ∑ e, u (G.src e) * G.q l h e = ∑ i, u i := by
  have he := collect (fun e => u (G.src e) * G.q l h e) G.src (fun _ => 1)
  simp only [mul_one] at he
  exact he.symm.trans (sum_congr rfl fun i _ => G.row_scale l h u i)

theorem flow (o : S) : G.Flow (G.edgeFlow l h o) := by
  let Q := G.shadow l h
  constructor
  · exact ⟨fun e => (mul_pos (Q.weight_pos o _) (G.q_positive l h e)).le,
      (G.scale_total l h (Q.weight o)).trans (Q.weight_sum o)⟩
  · intro j
    unfold edgeFlow
    rw [G.row_scale l h (Q.weight o),←Q.stationary o j]
    change G.incoming _ j = ∑ i, Q.weight o i *
      ∑ e, Q.p i e * (if G.dst e = j then 1 else 0)
    simp_rw [Q,G.row l h,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp [mul_ite]

theorem prob_flow (o : S) (e : E) : G.prob (G.edgeFlow l h o) e = G.q l h e := by
  unfold prob edgeFlow
  rw [G.row_scale l h ((G.shadow l h).weight o), mul_div_cancel_left₀ _
    ((G.shadow l h).weight_pos o (G.src e)).ne']

end RenewableSelfRevision.Entry.Graph
