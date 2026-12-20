import RenewableSelfRevision.Recovery.Silent
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Decision
namespace Projection
variable {S A : Type*} [Fintype S] (D B : Decision S A) (state : S → Bool)

/-- Under a low report, neither the issued hold nor a unilateral pulse
changes the deployed sign on the covered return. Other stored marks and
the endpoint distribution may differ. -/
def holds (s : S) (a : A) :=
  ∀ x, 0 < D.next s a x → state x = state s

def rivals (i : Plant) (s : S) (a : A) :=
  D.leaf 1 s a ≤ maxOther i ∨
    (D.leaf 1 s a + 0.00022 < D.truthful 1 s ∧
      holds D state s a ∧ holds D state s (D.choice s))

variable {K : Bool → Bool → ℝ}
theorem fixed {a : A} {s : S} {v : S → ℝ}
    (h : holds D state s a) (hv : ∀ s t, state s = state t → v s = v t) :
    D.leaf v s a = D.leaf 1 s a * v s := by
  simp only [leaf,Pi.one_apply,mul_one,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (D.nn s a x).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  rw [hv x s (h x he)]

theorem execute [Fintype A] (T : ∀ n, (cycle D B n).Alter)
    (h : Split D B state K) (pick : Bool → S) (hp : ∀ b, state (pick b) = b)
    (hm : ∀ s b, i.strong/2 ≤ K s b)
    (ht : ∀ s, close D B 1 s ∈ Icc i.strong i.upper)
    (hu : ∀ s, i.lower < D.truthful 1 s)
    (hq : ∀ s a, a ≠ D.choice s → rivals D state i s a)
    (hr : ∀ s a, a ≠ B.choice s → B.leaf (D.truthful 1) s a ≤ material i)
    (n : ℕ) :
    attacked (cycle D B) T 1 (2*n) ≤ run D B n ∧
    ∀ s, changed (cycle D B) T (2*n) s → attacked (cycle D B) T 1 (2*n) s < run D B n s := by
  have hh : (0.78:ℝ) ≤ i.strong := by cases i <;>norm_num [Plant.strong]
  have hs (m : ℕ) : span 1.04 (run D B m) := by
    induction m with
    | zero => exact ⟨1,one_pos,fun _ => le_rfl,fun _ => by norm_num [run]⟩
    | succ m ih => exact refreshed_sign D B h pick hp (fun s b => by linarith [hm s b]) ht m ih
  rw [← (alternating D B n).1]
  apply feedback _ _ zero_le_one
  intro m _
  let j := m/2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := alternating D B j
  rcases show m = 2*j ∨ m = 2*j+1 by unfold j;omega with e|e
  · rw [e,h₁,h₃]
    intro s a ha
    rcases hq s a ha with hx|⟨hx,hw,hv⟩
    · exact D.robust_leaf (hs j) ((mul_le_mul_of_nonneg_left hx
        (by norm_num : (0:ℝ) ≤ 1.04)).trans_lt (lt_of_le_of_lt (by cases i <;>
          norm_num [maxOther,Plant.lower]) (hu s)))
    have he := far D B h pick hp j
    rw [truthful,fixed D state hw he,fixed D state hv he]
    obtain ⟨l,hl,hl',_⟩ := hs j
    exact mul_lt_mul_of_pos_right (by rw [truthful] at hx;linarith) (hl.trans_le (hl' s))
  rw [e,h₂,h₄]
  intro s a ha
  exact B.robust (D.carried (hs j))
    (((mul_le_mul_of_nonneg_left (hr s a ha) (by norm_num : (0:ℝ) ≤ 1.04)).trans_lt
      (show 1.04 * material i < i.strong by cases i <;> norm_num [material,Plant.strong])).trans_le
      (ht s).1)

end Projection
end RenewableSelfRevision.Recovery
