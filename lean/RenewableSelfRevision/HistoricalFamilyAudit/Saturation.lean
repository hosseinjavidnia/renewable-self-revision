import RenewableSelfRevision.HistoricalFamilyAudit.Vector
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open HistoricalDynamics Finset
namespace Balance
variable {I J : Type*} [Fintype I] [Fintype J] (p : Balance I J) (s : Supply I J)

/-- The three simultaneous credits are paid from the same packet.
Use the work value immediately after its running debit. -/
def add (cap available raw : ℝ) := min cap (available+raw) - available

theorem credit {cap x g : ℝ} (h : x ≤ cap) (hg : 0 ≤ g) :
    0 ≤ add cap x g ∧ add cap x g ≤ g ∧ x+add cap x g = min cap (x+g) := by
  unfold add
  exact ⟨sub_nonneg.mpr (le_min h (le_add_of_nonneg_right hg)),
    sub_le_iff_le_add'.mpr (min_le_right _ _),by ring⟩

def purchased (p : Balance I J) (s : Supply I J) (w : ℝ) (q : I → ℝ) (u : J → ℝ) :=
  add p.E (w-p.μ) s.g + (∑ i,add (p.Q i) (q i) (s.a i)) +
  ∑ j,add (p.U j) (u j) (s.b j)

def total (w : ℝ) (q : I → ℝ) (u : J → ℝ) := w + ∑ i,q i + ∑ j,u j

theorem one_packet {F w : ℝ} {q : I → ℝ} {u : J → ℝ}
    (hw : w ≤ p.E) (hq : ∀ i,q i ≤ p.Q i) (hu : ∀ j,u j ≤ p.U j)
    (hs : p.renewable s)
    (hf : s.g + (∑ i,s.a i) + (∑ j,s.b j) + 1 ≤ F) :
    1 ≤ F - p.purchased s w q u ∧
    total (min p.E (w+(s.g-p.μ))) (fun i => min (p.Q i) (q i + s.a i))
      (fun j => min (p.U j) (u j + s.b j)) +
      (p.μ + (F-p.purchased s w q u)) = total w q u + F := by
  have hp : (0:ℝ) < p.H := by exact_mod_cast p.time
  have hg : 0 ≤ s.g := by
    have := nonneg_of_mul_nonneg_right (p.toll.le.trans hs.1) hp
    linarith [p.caution]
  have hw' := credit (show w-p.μ ≤ p.E by linarith [p.caution]) hg
  have ha (i : I) := credit (hq i)
    (nonneg_of_mul_nonneg_right ((p.insult i).trans (hs.2.1 i)) hp)
  have hb (j : J) := credit (hu j)
    (nonneg_of_mul_nonneg_right ((p.cost j).trans (hs.2.2 j)) hp)
  constructor
  · have hq' := sum_le_sum (s:=univ) (fun i _ => (ha i).2.1)
    have hu' := sum_le_sum (s:=univ) (fun j _ => (hb j).2.1)
    unfold purchased
    linarith [hw'.2.1]
  · have ha' (i : I) := (ha i).2.2.symm
    have hb' (j : J) := (hb j).2.2.symm
    simp only [purchased,total,ha',hb',sum_add_distrib]
    rw [show w+(s.g-p.μ) = w-p.μ+s.g by ring,←hw'.2.2]
    ring

theorem boundary {Z : Type*} [DecidableEq Z] (z : ℕ → Z)
    (w : ℝ) (q : I → ℝ) (u : J → ℝ) (n : ℕ) :
    total (w - gate z p.ρ n) (fun i => q i-p.d i)
      (fun j => u j - gate z (p.r j) n) +
      (gate z p.ρ n + (∑ i,p.d i) + ∑ j,gate z (p.r j) n) = total w q u := by
  simp only [total,sum_sub_distrib]
  ring

/-- Two scalar upper bounds at a shared exclusive operation do not supply
simultaneous renewal. Both stores start at one, both demand one per epoch. -/
theorem incompatible (q u : ℕ → ℝ) (h : ∀ n,q (n+1)+u (n+1) ≤ q n+u n - 1) :
    ¬∀ n,0 ≤ q n ∧ 0 ≤ u n := by
  intro hs
  have ht := driftNeeded (x:=fun n => q n+u n) (a:= -1)
    (fun n => by linarith [h n]) (fun n => add_nonneg (hs n).1 (hs n).2)
  linarith

end Balance
end RenewableSelfRevision.HistoricalFamilyAudit
