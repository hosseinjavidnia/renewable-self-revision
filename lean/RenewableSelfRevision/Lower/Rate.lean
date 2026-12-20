import RenewableSelfRevision.Lower.Test
import RenewableSelfRevision.Upper.Rates

/-! Normalization at fixed capacity. All tolerance quantifiers are inside
the capacity threshold. No existence of a per-capacity log limit is needed. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Filter Topology Real
open scoped Classical
variable {S A X : Type*} [Fintype A]
  (Q : Law S A) (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
  {B c base r q D K : ℝ} {N : ℕ}

def normalization (base D K : ℝ) :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ i w, F B ε i w →
    exp (w.length * (base - D*ε) - K) * Q.weightPath i w ≤ p i w

theorem normalized_mass (hp : normalization Q p F base D K) (hB : 0 < B)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (i : S) :
    exp (n * (base-D*ε) - K) * Q.probability n i (F B ε i) ≤
      Upper.mass p i (F B ε i) n := by
  rw [probability,Law.expect,Upper.mass,mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [smul_eq_mul]
  split_ifs with h
  · rw [mul_one,← (mem_histories ..).mp hw]
    exact hp B ε hB hε i w h
  · simp

def exponent (Q : Law S A) (F : ℝ → ℝ → S → List A → Prop) (B q : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
    exp (n*q) ≤ Q.probability n i (F B ε i)

theorem restore (hp : normalization Q p F base D K) (hB : 0 < B)
    (h : exponent Q F B q) (hr : r/B^2 < q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i,
      exp (n*(base+r/B^2)) ≤ Upper.mass p i (F B ε i) n := by
  filter_upwards [Upper.remove_costs hr D K,self_mem_nhdsWithin] with ε hε he
  filter_upwards [hε,h ε he] with n hn hq
  intro i
  apply le_trans _ (normalized_mass Q p F hp hB he n i)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hq i) (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem from_blocks [Nonempty X] (A' : ℝ → ℕ → S × X → ℝ) (hN : 0 < N)
    (hc : 0 < c)
    (hs : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ s,
      (c/2 * exp (-η)) ^ k / 2 ≤ A' (k*η) k s)
    (hf : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ ε : ℝ, 0 < ε →
      ∀ k n : ℕ, 0 < k → n ≤ k*N → k*N ≤ n+N →
      ∀ r : ℝ, a*r+b ≤ n*ε → ∀ (i : S) (x : X), A' r k (i,x) ≤ Q.probability n i (F B ε i))
    (hr : (N:ℝ)*q < log (c/2)) : exponent Q F B q := by
  obtain ⟨a,b,ha,_,h⟩ := hf
  intro ε hε
  obtain ⟨η,hη,hh⟩ := cut_parameters (b := b) hN hc ha hε hr
  filter_upwards [hh,(count_growth hN).eventually (hs η hη)] with n hn hb
  intro i
  let x := Classical.arbitrary X
  exact (hn.2.trans (hb (i,x))).trans (h ε hε _ n (Nat.succ_pos _) (count_ge hN n)
    (count_le N n) _ hn.1 i x)

theorem squeeze (hN : 0 < N) (hr : N*(r/B^2) < log (c/2)) :
    ∃ q, r/B^2 < q ∧ (N:ℝ)*q < log (c/2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨q,hq,hq'⟩ := exists_between ((lt_div_iff₀' hn).mpr hr)
  exact ⟨q,hq,(lt_div_iff₀' hn).mp hq'⟩

end RenewableSelfRevision.Lower
