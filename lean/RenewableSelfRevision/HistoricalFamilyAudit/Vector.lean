import RenewableSelfRevision.HistoricalDynamics.Epoch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.UpperLower.Basic

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open HistoricalDynamics

structure Balance (I J : Type*) where
  E : ℝ
  Q : I → ℝ
  U : J → ℝ
  d : I → ℝ
  r : J → ℝ
  μ : ℝ
  ρ : ℝ
  H : ℕ
  time : 0 < H
  caution : 0 ≤ μ
  toll : 0 < ρ
  insult : ∀ i, 0 ≤ d i
  cost : ∀ j, 0 ≤ r j
  consumed : ∃ j, 0 < r j

structure Supply (I J : Type*) where
  g : ℝ
  a : I → ℝ
  b : J → ℝ

variable {I J Z : Type*}

namespace Balance

def startup (p : Balance I J) :=
  p.ρ + p.μ < p.E ∧ (∀ i, p.d i < p.Q i) ∧ ∀ j, p.r j ≤ p.U j

def renewable (p : Balance I J) (s : Supply I J) :=
  p.ρ ≤ p.H * (s.g - p.μ) ∧ (∀ i,p.d i ≤ p.H * s.a i) ∧ ∀ j,p.r j ≤ p.H * s.b j

def gate [DecidableEq Z] (z : ℕ → Z) (t : ℝ) (n : ℕ) :=
  if z (n+1) = z n then 0 else t

def during (cap net : ℝ) (H : ℕ) (d : ℕ → ℝ) (n i : ℕ) :=
  fill cap net (stock cap net H d n - d n) i

/-- z 0 is the installed mode. The demand of epoch n is z (n+1). The q stock
is taken immediately before the insult that opens this boundary. -/
def viable [DecidableEq Z] (p : Balance I J) (s : Supply I J) (z : ℕ → Z) :=
  ∀ n k, k < p.H →
    p.μ < during p.E (s.g-p.μ) p.H (gate z p.ρ) n k ∧
    (∀ i, 0 < during (p.Q i) (s.a i) p.H (fun _ => p.d i) n k) ∧
    ∀ j, 0 ≤ during (p.U j) (s.b j) p.H (gate z (p.r j)) n k

theorem worst {cap net toll : ℝ} {H : ℕ} (ht : 0 ≤ toll)
    {guard : ℝ → Prop} (floor : ∀ x, guard x → 0 ≤ x)
    (h : ∀ n, guard (during cap net H (fun _ => toll) n 0)) :
    guard (cap - toll) ∧ toll ≤ H * net := by
  let x := stock cap net H (fun _ => toll)
  have he (n : ℕ) : guard (x n - toll) := h n
  have hd (n : ℕ) : x (n+1) ≤ x n + ((H:ℝ)*net-toll) := by
    change fill cap net (x n-toll) H ≤ _
    linarith [fillUpper cap net (x n-toll) H]
  have hn := driftNeeded hd (fun n => by linarith [floor _ (he n)])
  exact ⟨he 0, by linarith⟩

theorem alternate [DecidableEq Z] {x y : Z} (h : x ≠ y) :
    ∃ z : ℕ → Z, z 0=x ∧ ∀ n, z (n+1) ≠ z n := by
  let z : ℕ → Z := Nat.rec (motive := fun _ => Z) x (fun _ k => if k=x then y else x)
  refine ⟨z,rfl,fun n => ?_⟩
  change (if z n=x then y else x) ≠ z n
  by_cases hn : z n=x
  · simp [hn,h.symm]
  · simp [hn,Ne.symm hn]

variable (p : Balance I J) (s : Supply I J)

theorem necessary [DecidableEq Z] {z : ℕ → Z} (hz : ∀ n, z (n+1) ≠ z n)
    (h : p.viable s z) : p.startup ∧ p.renewable s := by
  have hgate (t : ℝ) : gate z t = fun _ => t := by funext n; simp [gate,hz n]
  have he (n : ℕ) := h n 0 p.time
  simp only [hgate] at he
  have hw := worst (guard := fun x => p.μ < x) p.toll.le
    (fun _ h => p.caution.trans h.le) (fun n => (he n).1)
  have hq (i : I) := worst (guard := fun x => 0 < x) (p.insult i)
    (fun _ h => h.le) (fun n => (he n).2.1 i)
  have hu (j : J) := worst (guard := fun x => 0 ≤ x) (p.cost j)
    (fun _ h => h) (fun n => (he n).2.2 j)
  exact ⟨⟨by linarith [hw.1],fun i => by linarith [(hq i).1],
      fun j => by linarith [(hu j).1]⟩,
    hw.2,fun i => (hq i).2,fun j => (hu j).2⟩

theorem feeBounds [DecidableEq Z] (z : ℕ → Z) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ gate z t n ∧ gate z t n ≤ t := by
  unfold gate
  split <;> simp [ht]

theorem sufficient [DecidableEq Z] (hb : p.startup) (hs : p.renewable s) (z : ℕ → Z) :
    p.viable s z := by
  intro n k hk
  refine ⟨?_,fun i => ?_,fun j => ?_⟩
  · exact (regularThreshold (guard := fun x => p.μ < x) p.time p.toll.le
      (fun _ _ h hu => hu.trans_le h) (fun _ h => p.caution.trans h.le)).2
      ⟨by linarith [hb.1],hs.1⟩ _ (feeBounds z p.toll.le) n k hk
  · exact (regularThreshold (guard := fun x => 0 < x) p.time (p.insult i)
      (fun _ _ h hu => hu.trans_le h) (fun _ h => h.le)).2
      ⟨by linarith [hb.2.1 i],hs.2.1 i⟩ _ (fun _ => ⟨p.insult i,le_rfl⟩) n k hk
  · exact (regularThreshold (guard := fun x => 0 ≤ x) p.time (p.cost j)
      (fun _ _ h hu => hu.trans h) (fun _ h => h)).2
      ⟨by linarith [hb.2.2 j],hs.2.2 j⟩ _ (feeBounds z (p.cost j)) n k hk

theorem threshold [DecidableEq Z] [Nontrivial Z] (c : Z) :
    (∀ z : ℕ → Z, z 0=c → p.viable s z) ↔ p.startup ∧ p.renewable s := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := exists_ne c
    obtain ⟨z,hz,ha⟩ := alternate hy.symm
    exact p.necessary s ha (h z hz)
  · exact fun h z _ => p.sufficient s h.1 h.2 z

theorem simultaneous [DecidableEq Z] (hs : p.renewable s) (z : ℕ → Z) (n : ℕ) :
    stock p.E (s.g-p.μ) p.H (gate z p.ρ) n = p.E ∧
    (∀ i, stock (p.Q i) (s.a i) p.H (fun _ => p.d i) n = p.Q i) ∧
    ∀ j, stock (p.U j) (s.b j) p.H (gate z (p.r j)) n = p.U j := by
  have hp : (0:ℝ) < p.H := by exact_mod_cast p.time
  refine ⟨epochFull (nonneg_of_mul_nonneg_right (p.toll.le.trans hs.1) hp) hs.1
    (feeBounds z p.toll.le) n,fun i => ?_,fun j => ?_⟩
  · exact epochFull (nonneg_of_mul_nonneg_right ((p.insult i).trans (hs.2.1 i)) hp)
      (hs.2.1 i) (fun _ => ⟨p.insult i,le_rfl⟩) n
  · exact epochFull (nonneg_of_mul_nonneg_right ((p.cost j).trans (hs.2.2 j)) hp)
      (hs.2.2 j) (feeBounds z (p.cost j)) n

end Balance
end RenewableSelfRevision.HistoricalFamilyAudit
