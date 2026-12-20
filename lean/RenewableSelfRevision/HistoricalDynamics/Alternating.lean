import RenewableSelfRevision.HistoricalDynamics.Envelope
import RenewableSelfRevision.Predictor.Poisson

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Descendants
open Predictor Set Filter Topology Matrix Real Finset Sparse

theorem poissonPGF (a s : ℝ) :
    HasSum (fun i : ℕ => poisson a i * s^i) (exp (a*(s-1))) := by
  have hh := (poisson_sum (a*s)).mul_left (exp (a*(s-1)))
  rw [mul_one] at hh
  refine hh.congr_fun ?_
  intro n
  unfold poisson
  rw [← mul_assoc,← exp_add, show a*(s-1) + -(a*s) = -a by ring,mul_pow]
  ring

def pair (a b : ℝ) : Matrix Bool Bool ℝ := Matrix.of fun i j =>
  if i = j then 0 else if i then b else a

theorem pairNN {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : NN (pair a b) := by
  intro i j
  cases i <;> cases j <;> simp [pair,ha,hb]

theorem alternatingRec (a b : ℝ) (n : ℕ) :
    1-generation (pair a b) (2*(n+1)) false =
      exp (a*(exp (b*((1-generation (pair a b) (2*n) false)-1))-1)) := by
  rw [show 2*(n+1) = 2*n+2 by omega,generation,generation]
  simp [step,mulVec,dotProduct,pair]

  ring

theorem alternating {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < survival (pair a b) false ↔ 1 < a*b := by
  have hK := pairNN ha hb
  obtain h|ha := ha.eq_or_lt
  · subst a
    have hh := congrFun (fixed hK) false
    simp [step,mulVec,dotProduct,pair] at hh
    norm_num [pair,← hh]
  obtain h|hb := hb.eq_or_lt
  · subst b
    have ht := congrFun (fixed hK) true
    have hf := congrFun (fixed hK) false
    simp [step,mulVec,dotProduct,pair] at ht hf
    rw [← ht] at hf
    simp at hf
    norm_num [pair,← hf]
  let r := √(a*b)
  have hr : 0 < r := by unfold r; positivity
  let v : Bool → ℝ := fun i => if i then r else a
  have hv : ∀ i, 0 < v i := by intro i; cases i <;> simp [v,hr,ha]
  have he : pair a b *ᵥ v = r • v := by
    funext i
    cases i <;> simp [pair,mulVec,dotProduct,v,mul_comm]
    unfold r
    rw [Real.mul_self_sqrt (by positivity)]
  have heq : 1 < r ↔ 1 < a*b := by
    have hx : r^2 = a*b := Real.sq_sqrt (by positivity)
    constructor <;> intro h <;> nlinarith
  rw [← heq]
  constructor
  · intro h
    exact lt_of_not_ge (fun h' => h.ne' (dies hK hv he h' _))
  · intro h
    have hs := (div_pos (sub_pos.mpr h) hr).trans_le (scalarLower h)
    exact (mul_pos (div_pos hs (lt_max_of_lt_left ha)) (hv false)).trans_le
      (envelopeLower hK hv he hr.le (max a r)
        (by intro i; cases i <;> simp [v]) false)

theorem totals (a b : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a*(a*b)^i + (a*b)^(i+1))) =
      (a+a*b)*∑ i ∈ range n, (a*b)^i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ]; ring

end RenewableSelfRevision.HistoricalDynamics.Descendants
