import RenewableSelfRevision.Formation.Hard

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)

def pays (act : Bool) (x : Letter A) := act && x.1
def missed (act : Bool) (x : Letter A) := !act && x.1
def after (B stock : ℝ) (act : Bool) (x : Letter A) :=
  min B (stock - flag (pays act x) + flag x.2.1)

def state (i : S) (act : Bool) (x : Letter A) :=
  if pays act x then P.dest i x.2.2 else i

def mark (r : ℝ) (fresh : Bool) (i : S) (act : Bool) (x : Letter A) :=
  (if act then event J fresh i x else 0) - r

/-- A bypass on an offered period contributes passive mass b and
leaves the powered state unchanged. Its phantom move sums to one. -/
def probability (i : S) (act : Bool) (x : Letter A) :=
  if missed act x then s.u*s.b*s.coin x.2.1*P.eigen.q i x.2.2
  else (s.raw P).p i x

theorem prob_nn (i : S) (act : Bool) (x : Letter A) : 0 ≤ s.probability P i act x := by
  unfold probability
  split
  · exact mul_nonneg (mul_pos (mul_pos s.hu s.hb) (s.coin_pos _)).le (P.eigen.q_nonneg i _)
  exact (s.raw P).nn _ _

/-- score is evaluated on the centred accumulated mark. reserve=1
requires a full packet to remain even just after a withdrawal. -/
def continuation (B reserve r : ℝ) (fresh : Bool) (g : S → ℝ → ℝ → ℝ)
    (i : S) (k z : ℝ) (act : Bool) :=
  ∑ x, if reserve ≤ k - flag (pays act x) then
    s.probability P i act x *
      g (state P i act x) (after B k act x) (z+mark J r fresh i act x)
    else 0

def play (B reserve r : ℝ) (fresh free : Bool) (test : ℝ → Prop) :
    ℕ → S → ℝ → ℝ → ℝ
  | 0, _, _, z => if test z then 1 else 0
  | n+1,i,k,z =>
    let f := s.continuation P J B reserve r fresh (play B reserve r fresh free test n) i k z
    let greedy := f (decide (1 ≤ k))
    if free then max greedy (f false) else greedy

def observed (i : S) (reserve : ℝ) (fresh free : Bool) (size : ℝ → ℝ) : Entry.Experiment :=
  fun B ε n => s.play P J B reserve (s.rate P.eigen.law o J fresh)
    fresh free (fun z => size z ≤ n*ε) n i 1 0

theorem monotone (B reserve r : ℝ) (fresh free : Bool) {test test' : ℝ → Prop}
    (ht : ∀ z, test z → test' z) (n : ℕ) (i : S) (k z : ℝ) :
    s.play P J B reserve r fresh free test n i k z ≤
      s.play P J B reserve r fresh free test' n i k z := by
  induction n generalizing i k z with
  | zero =>
    rw [play,play]
    split_ifs <;> norm_num; grind
  | succ n ih =>
    have h (act : Bool) :
        s.continuation P J B reserve r fresh (s.play P J B reserve r fresh free test n) i k z act ≤
        s.continuation P J B reserve r fresh (s.play P J B reserve r fresh free test' n) i k z act := by
      refine sum_le_sum fun x _ => ?_
      split
      · exact mul_le_mul_of_nonneg_left (ih _ _ _) (s.prob_nn P i act x)
      exact le_rfl
    rw [play,play]
    split
    · exact max_le_max (h _) (h _)
    exact h _

theorem growing (i : S) (reserve : ℝ) (fresh free : Bool) (size : ℝ → ℝ) :
    Entry.Growing (s.observed P o J i reserve fresh free size) := by
  refine Eventually.of_forall fun _ _ _ _ he n => s.monotone P J _ _ _ _ _ ?_ _ _ _ _
  exact fun _ h => le_trans h (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (J : S → A → ℝ)
  {B reserve r : ℝ} {fresh free : Bool} {test : ℝ → Prop}

theorem play_nn (n : ℕ) (i : S) (k z : ℝ) :
    0 ≤ s.play P J B reserve r fresh free test n i k z := by
  induction n generalizing i k z with
  | zero => rw [play]; split <;> norm_num
  | succ n ih =>
    rw [play]
    have h (act : Bool) :
        0 ≤ s.continuation P J B reserve r fresh (s.play P J B reserve r fresh free test n)
          i k z act := by
      exact sum_nonneg fun x _ => by
        split
        · exact mul_nonneg (s.prob_nn P i act x) (ih _ _ _)
        exact le_rfl
    split
    · exact le_max_of_le_left (h _)
    exact h _

theorem always_greedy (n : ℕ) (i : S) (k z : ℝ) :
    s.continuation P J B reserve r fresh (s.play P J B reserve r fresh free test n)
      i k z (decide (1 ≤ k)) ≤ s.play P J B reserve r fresh free test (n+1) i k z := by
  rw [play]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem keep_reference (n : ℕ) (i : S) (k z : ℝ) (x : Letter A)
    (h : reserve ≤ k - flag x.1) (hr : 0 ≤ reserve) :
    (s.raw P).p i x * s.play P J B reserve r fresh free test n
      ((s.law P).dest i x) (min B (k - flag x.1 + flag x.2.1))
      (z+(event J fresh i x-r)) ≤
    if reserve ≤ k - flag (pays (decide (1 ≤ k)) x) then
      s.probability P i (decide (1 ≤ k)) x *
        s.play P J B reserve r fresh free test n
          (state P i (decide (1 ≤ k)) x) (after B k (decide (1 ≤ k)) x)
          (z+mark J r fresh i (decide (1 ≤ k)) x)
    else 0 := by
  rcases x with ⟨f,b,a⟩
  cases f
  · by_cases hk : 1 ≤ k <;>
      simp [pays,probability,missed,mark,event,state,after,h,hk,law,period]
  · have hk : 1 ≤ k := by simp [flag] at h; linarith
    simp [pays,probability,missed,mark,state,after,h,hk,law,period]
    exact le_rfl

end RenewableSelfRevision.Formation.Supply
