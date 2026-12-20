import RenewableSelfRevision.Supply.Balanced
import RenewableSelfRevision.Supply.Exponent

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler
open scoped Classical
variable {S E A J X : Type} [Fintype X] {D : Set E} {x : E → ℝ} {M : Menu S E A J}
  {a : S → A} {r : S} {c : E → ℕ} {N : ℕ}

structure UnitLaw (M : Menu S E A J) (X : Type) [Fintype X] where
  mode : X → S
  stock : X → J → ℝ
  weight : X → E → X → ℝ
  nn : 0 ≤ weight
  stocks : 0 ≤ stock
  bound : ∀ i e, ∑ j, weight i e j ≤ M.p e
  faithful : ∀ i e j, 0 < weight i e j → M.src e = mode i ∧ M.dst e = mode j
  book : ∀ i e j, 0 < weight i e j → ∀ t, stock j t ≤ stock i t + M.material e t

namespace UnitLaw
variable (L : M.UnitLaw X) {i j : X} {q : E → ℕ} {σ : ℕ → X → A}
  {f : ℕ → ℝ} {K B : ℝ} {n : ℕ}

def enough (i : X) (k : ℝ) := ∀ t, k ≤ L.stock i t

structure Replay (K B : ℝ) : Prop where
  nn : 0 ≤ K
  bounded : ∀ e t, -K ≤ M.material e t
  ample : ∀ i, L.enough i K → ∀ e, M.src e = L.mode i →
    ∑ j, L.weight i e j = M.p e
  clip : ∀ i, L.enough i K → ∀ e j, 0 < L.weight i e j → ∀ t,
    min (L.stock i t + M.material e t) (B-K) ≤ L.stock j t

variable [Fintype E]

def run (q : E → ℕ) (σ : ℕ → X → A) : ℕ → X → (ℕ → ℝ) → ℝ
  | 0,_,f => f 0
  | n+1,i,f => ∑ e, if σ n i = M.plan e then
      ∑ j, L.weight i e j * run q σ n j (fun k => f (q e + k)) else 0

theorem run_nn (hf : 0 ≤ f) : 0 ≤ L.run q σ n i f := by
  induction n generalizing f i with
  | zero => exact hf 0
  | succ n ih =>
    rw [run]
    refine sum_nonneg fun e _ => ?_
    split
    · exact sum_nonneg fun j _ => mul_nonneg (L.nn i e j) (ih (fun k => hf (q e + k)))
    exact le_rfl

theorem run_le {g : ℕ → ℝ} (hf : f ≤ g) : L.run q σ n i f ≤ L.run q σ n i g := by
  induction n generalizing f g i with
  | zero => exact hf 0
  | succ n ih =>
    rw [run,run]
    refine sum_le_sum fun e _ => ?_
    split
    · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (fun _ => hf _)) (L.nn i e j)
    exact le_rfl

theorem run_same {τ : ℕ → X → A} (h : ∀ m < n, σ m = τ m) :
    L.run q σ n i f = L.run q τ n i f := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    rw [run,run,h n (by omega)]
    refine sum_congr rfl fun e _ => ?_
    split
    · exact sum_congr rfl fun j _ => congrArg (_ * ·) (ih (fun m hm => h m (by omega)))
    rfl

theorem single_word (h : L.Replay K B) (hi : L.enough i K) {e : E}
    (hs : M.src e = L.mode i) {a : ℝ}
    (hc : ∀ j, 0 < L.weight i e j → a ≤ L.run q σ n j f) :
    M.p e * a ≤ ∑ j, L.weight i e j * L.run q σ n j f := by
  rw [←h.ample i hi e hs,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rcases (show 0 ≤ L.weight i e j from L.nn i e j).eq_or_lt with hz|hh
  · simp [←hz]
  exact mul_le_mul_of_nonneg_left (hc j hh) hh.le

omit [Fintype E] in
theorem covered (h : L.Replay K B) (hi : L.enough i K) {e : E}
    (he : 0 < L.weight i e j) {v : ℝ} {t : J} (hv : v+K ≤ B)
    (hu : v+K ≤ L.stock i t) : v ≤ L.stock j t := by
  refine le_trans (le_min ?_ (le_sub_iff_add_le.mpr hv)) (h.clip i hi e j he t)
  linarith only [hu,h.bounded e t]

end UnitLaw
end RenewableSelfRevision.Supply.Menu
