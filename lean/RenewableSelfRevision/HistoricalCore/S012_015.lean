import RenewableSelfRevision.HistoricalCore.S012_012_014
import RenewableSelfRevision.Predictor.Distance

/-! S12.15. Fixed geometry, resolutions and material roles.
The finite response bound uses the uniformization proof of Predictor.perturb. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Atlas
open Set RenewableSelfRevision.Predictor
open scoped Matrix Matrix.Norms.Operator Classical

theorem finiteError {S : Type*} [Fintype S] {Q R : Matrix S S ℝ} {ν f : S → ℝ}
    {T δ : ℝ} (h : Killed Q) (h' : Killed R) (hn : Law ν) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ T) (he : ‖Q-R‖ ≤ δ) :
    |payoff ν (flow Q T) f - payoff ν (flow R T) f| ≤ T*δ :=
  (payoff_norm hn hf).trans ((perturb h h' ht).trans (mul_le_mul_of_nonneg_left he ht))

theorem responseError {a b c d r : ℝ} (h : |a-b| ≤ r) (g : |c-d| ≤ r) :
    abs (|a-c| - |b-d|) ≤ 2*r := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show (a-c)-(b-d) = (a-b)-(c-d) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem sameSide {a b k r : ℝ} (h : |a-b| ≤ r) (m : r < |a-k|) :
    (a ≤ k ↔ b ≤ k) ∧ (k ≤ a ↔ k ≤ b) := by
  rw [abs_le] at h
  rcases lt_abs.mp m with h'|h'
  all_goals constructor <;> constructor <;> intro <;> linarith

namespace Survey
variable {V I : Type*} (P : Survey V I) (q : Set V → I → ℝ)

def replace := {P with measured := q}

theorem robust {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A i, |P.measured A i - q A i| ≤ r)
    (hm : ∀ A i, P.baseline i → 2*r < |P.measured A i - P.threshold i|)
    (ht : ∀ A i, 2*r < abs (|P.measured A i - P.measured univ i| - P.tol i)) :
    P.passes = (P.replace q).passes ∧ minima P.passes = minima (P.replace q).passes := by
  have hb (A : Set V) : (∀ i, P.baseline i → P.threshold i ≤ P.measured A i) ↔
      (∀ i, P.baseline i → P.threshold i ≤ q A i) := by
    refine forall_congr' (fun i => ?_)
    apply imp_congr_right
    intro hi
    exact (sameSide (h A i) ((show r ≤ 2*r by linarith).trans_lt (hm A i hi))).2
  have hd (A : Set V) (i : I) := (sameSide (responseError (h A i) (h univ i)) (ht A i)).1
  have he : P.passes = (P.replace q).passes := by
    ext A
    simp only [passes,replace,intact,mem_setOf_eq,hb,hd]
  exact ⟨he,congrArg minima he⟩

def maximal (s : V) (k : ℝ) :=
  (∀ i, |P.measured {s}ᶜ i - P.measured univ i| ≤ k) ∧
  ∃ i, |P.measured {s}ᶜ i - P.measured univ i| = k

theorem stableAnchor {r κ d : ℝ} (s : V)
    (h : ∀ A i, |P.measured A i - q A i| ≤ r)
    (hd : P.maximal s d) (hg : 2*r < |d-κ|) :
    P.anchor s κ ↔ (P.replace q).anchor s κ := by
  obtain ⟨i,hi⟩ := hd.2
  have he (j : I) := abs_le.mp (responseError (h {s}ᶜ j) (h univ j))
  change (∃ i, κ < |P.measured {s}ᶜ i - P.measured univ i|) ↔
    (∃ i, κ < |q {s}ᶜ i - q univ i|)
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨i,?_⟩
    rcases lt_abs.mp hg with h'|h' <;> linarith [he i,hd.1 j]
  rintro ⟨j,hj⟩
  refine ⟨i,?_⟩
  rcases lt_abs.mp hg with h'|h' <;> linarith [he j,hd.1 j]

end Survey
end RenewableSelfRevision.HistoricalCore.Atlas
