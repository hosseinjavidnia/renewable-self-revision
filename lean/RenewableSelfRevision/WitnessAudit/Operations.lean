import RenewableSelfRevision.WitnessAudit.Phase
import RenewableSelfRevision.HistoricalFormation.Reach

noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open Finset
open scoped Classical

structure Rates where
  a : ℝ
  b : ℝ
  k : ℝ
  g : ℝ
  d : ℝ
  s : ℝ
  c : ℝ
  w : ℝ
  ha : 0 < a
  hb : 0 < b
  hk : 0 < k
  hg : 0 < g
  hd : 0 ≤ d
  hs : 0 < s
  hc : 0 < c
  hw : 0 < w

namespace Rates
variable (r : Rates)

def cap (m : ℕ) := r.a + r.b + r.k + (m:ℝ)*(m-1)*r.g + m*r.d + r.s + r.c + r.w
def hazard (n links sites : ℕ) (y : ℝ) (start inst charge : ℕ) :=
  r.a + r.b*n + y*(start*r.k*n + links*r.g + sites*r.d + inst*r.s + charge*r.c) + r.w

theorem upper {n links sites m start inst charge : ℕ} {y : ℝ}
    (hm : 1 ≤ m) (hn : n ≤ 1) (hl : links ≤ m*(m-1)) (hi : sites ≤ m)
    (hu : y ≤ 1) (hx : start ≤ 1) (hs : inst ≤ 1) (hc : charge ≤ 1) :
    r.hazard n links sites y start inst charge ≤ r.cap m := by
  have hb := r.hb.le
  have hg := r.hg.le
  have hd := r.hd
  have hk := r.hk.le
  have hs' := r.hs.le
  have hc' := r.hc.le
  have he : (links:ℝ) ≤ (m:ℝ)*(m-1) := by
    have hh : (links:ℝ) ≤ ((m*(m-1):ℕ):ℝ) := by exact_mod_cast hl
    simpa [Nat.cast_sub hm] using hh
  unfold hazard cap
  rw [show r.a + r.b + r.k + (m:ℝ)*(m-1)*r.g + m*r.d + r.s + r.c + r.w =
    r.a + r.b*1 + 1*(1*r.k*1 + (m:ℝ)*(m-1)*r.g + m*r.d + 1*r.s + 1*r.c) + r.w by ring]
  gcongr <;> norm_cast

theorem positive {m : ℕ} (hm : 1 ≤ m) : 0 < r.cap m := by
  have h : (0:ℝ) ≤ m - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have := r.ha
  have := r.hb
  have := r.hk
  have := r.hg
  have := r.hd
  have := r.hs
  have := r.hc
  have := r.hw
  unfold cap
  positivity
end Rates

variable {S : Type} [Fintype S] (R : S → S → Prop) (s : S)
theorem bound_edges (A : Finset S) :
    ((A ×ˢ Aᶜ).filter (fun p => R p.1 p.2)).card ≤ Fintype.card S * (Fintype.card S - 1) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_compl]
  rcases Nat.eq_zero_or_pos A.card with ha|ha
  · simp [ha]
  exact Nat.mul_le_mul (card_le_univ A) (Nat.sub_le_sub_left ha _)

inductive Stage (S : Type)
  | empty | unit | growing (A : Finset S) | installed | partialStock | done

open Stage
variable (r : Rates) (ε : ℝ)

inductive Step : Stage S → Stage S → ℝ → Prop where
  | receive : Step empty unit r.a
  | start : Step unit (growing {s}) (r.k*ε)
  | add {A : Finset S} {x y : S} (hx : x ∈ A) (hy : y ∉ A) (he : R x y) :
    Step (growing A) (growing (insert y A)) (r.g*ε)
  | install : Step (growing univ) installed (r.s*ε)
  | first : Step installed partialStock (r.c*ε)
  | second : Step partialStock done (r.c*ε)

def store : Stage S → ℕ
  | empty | unit => 0
  | growing A => A.card
  | installed => Fintype.card S + 1
  | partialStock => Fintype.card S + 2
  | done => Fintype.card S + 3

def packet : Stage S → ℕ
  | empty => 0
  | _ => 1

theorem credit {x z : Stage S} {q : ℝ} (h : Step R s r ε x z q) :
    store z + packet x = store x + 2*packet x := by
  cases h with
  | add _ hy _ => simp [store,packet,card_insert_of_notMem hy]
  | _ => simp [store,packet]

theorem loss {A : Finset S} {i : S} (hi : i ∈ A) :
    store (growing (A.erase i)) + 1 = store (growing A) := by
  simp [store,card_erase_add_one hi]

theorem link : store (done : Stage S) = Fintype.card S - 2 + 1 + meter 0
    ↔ 2 ≤ Fintype.card S := by
  rw [show meter 0 = 4 from rfl,store]
  omega

end RenewableSelfRevision.WitnessAudit
