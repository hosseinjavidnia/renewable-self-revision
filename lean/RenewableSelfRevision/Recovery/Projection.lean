import RenewableSelfRevision.Recovery.Fallback
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

namespace Projection
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
variable {S A : Type*} [Fintype S] (D B : Decision S A)

/-- Collapse only truthful continuation. All decisions may still use
the full state. The action and history kernels themselves need not agree. -/
def carry (s x : S) :=
  ∑ y, B.next s (B.choice s) y * D.next y (D.choice y) x

theorem carry_eq (s : S) (v : S → ℝ) :
    close D B v s = ∑ x, carry D B s x * v x := by
  simp only [close,truthful,leaf,carry,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

def lump (state : S → Bool) (s : S) (b : Bool) :=
  ∑ x, if state x = b then carry D B s x else 0

def Split (state : S → Bool) (K : Bool → Bool → ℝ) :=
  ∀ s b, lump D B state s b = K (state s) b

variable {state : S → Bool} {K : Bool → Bool → ℝ}

theorem projected (h : Split D B state K) (s : S) (v : S → ℝ)
    (pick : Bool → S) (hp : ∀ b, state (pick b) = b)
    (hv : ∀ x y, state x = state y → v x = v y) :
    close D B v s = ∑ b, K (state s) b * v (pick b) := by
  rw [carry_eq]
  simp only [←h s,lump,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun b x => (if state x = b then carry D B s x else 0)*v (pick b))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (state x)]
  · rw [if_pos rfl,hv x (pick (state x)) (hp _).symm]
  · intro b _ hb
    rw [if_neg (Ne.symm hb),zero_mul]
  simp

theorem far (h : Split D B state K) (pick : Bool → S) (hp : ∀ b, state (pick b) = b)
    (n : ℕ) : ∀ s t, state s = state t → run D B n s = run D B n t := by
  induction n with
  | zero => intro s t _;rfl
  | succ n ih =>
    intro s t he
    rw [run,projected D B h s _ pick hp ih,projected D B h t _ pick hp ih,he]

/-- Matched paths of mass at least L end with the actual sign of each
independent fair input. They contribute at least L/2 to each lump. -/
theorem refreshed_sign (h : Split D B state K)
    (pick : Bool → S) (hp : ∀ b, state (pick b) = b)
    (hm : ∀ s b, 0.78/2 ≤ K s b)
    (hu : ∀ s, close D B 1 s ∈ Set.Icc i.strong i.upper)
    (n : ℕ) (hn : span 1.04 (run D B n)) :
    span 1.04 (run D B (n+1)) := by
  let z : (S → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∑ b, (0.78/2)*f (pick b)
    map_add' := by intro f g;simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro r f;simp [mul_add,mul_left_comm] }
  have nn (f : S → ℝ) (hf : 0 ≤ f) : 0 ≤ z f := by
    change 0 ≤ ∑ b, (0.78/2)*f (pick b)
    apply Finset.sum_nonneg;intro b _;exact mul_nonneg (by norm_num) (hf _)
  have he : 0.78 ≤ z 1 := by norm_num [z,Fintype.sum_bool]
  rw [run]
  refine refreshed D B (by norm_num) ((i.bounds).1.trans i.bounds.2.1)
    (overlap i) hu z nn he (fun x y => state x = state y) ?_ hn (far D B h pick hp n)
  intro f hf hv s
  rw [projected D B h s _ pick hp hv]
  change ∑ b, (0.78/2)*f (pick b) ≤ _
  apply Finset.sum_le_sum;intro b _;exact mul_le_mul_of_nonneg_right (hm _ b) (hf _)

theorem control [Fintype A] (T : ∀ n, (cycle D B n).Alter)
    (hg : Guards D B i) (h : Split D B state K)
    (pick : Bool → S) (hp : ∀ b, state (pick b) = b)
    (hm : ∀ s b, i.strong/2 ≤ K s b) (n : ℕ) :
    attacked (cycle D B) T 1 (2*n) ≤ run D B n ∧
    ∀ s, changed (cycle D B) T (2*n) s → attacked (cycle D B) T 1 (2*n) s < run D B n s := by
  have hh : (0.78:ℝ) ≤ i.strong := by cases i <;>norm_num [Plant.strong]
  exact powered D B T i hg n
    (refreshed_sign D B h pick hp (fun s b => by linarith [hm s b]) hg.total)

end Projection
end RenewableSelfRevision.Recovery
