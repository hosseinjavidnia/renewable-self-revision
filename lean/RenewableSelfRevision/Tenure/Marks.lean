import RenewableSelfRevision.Tenure.Scales
import RenewableSelfRevision.Size.Physical
import RenewableSelfRevision.Sensitivity.Observed

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Perron Transport Sensitivity Markov Finset
open scoped Classical

variable {p : ℕ → ℝ} {κ γ : ℝ} {S A V : Type*} [Fintype S] [Nonempty S] [Fintype A]
  (M : Block S A) (J : S → A → ℝ) (R : Routes M.eigen.law V) (o : S) (r : ℝ)

def rejected (B n : ℕ) :=
  M.mass o (fun w => R.paid B o (fun _ => B) w ∧ total M J o w ≤ r*n) n / M.eigen.root^n

def frequent (B n : ℕ) :=
  M.mass o (fun w => R.paid B o (fun _ => B) w ∧ r*n < total M J o w) n / M.eigen.root^n

theorem split (B n : ℕ) :
    rejected M J R o r B n + frequent M J R o r B n = normalized M R o B n := by
  rw [rejected,frequent,normalized,←add_div,survival,Block.mass,Block.mass,Block.mass]
  congr 1
  let G := (histories A n).filter (R.paid B o (fun _ => B))
  have h := Finset.sum_filter_add_sum_filter_not G (fun w => total M J o w ≤ r*n)
    (M.weight o)
  convert h using 2 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;>
    ext <;> simp [G,and_assoc]

theorem rejection (hp : Formation p κ γ) (hr : r < M.localMean J o) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ n : ℕ, 0 ≤ mix p (rejected M J R o r) n ∧
      mix p (rejected M J R o r) n ≤ C * exp (-c*n) := by
  obtain ⟨C,c,hC,hc,h⟩ := low_current M J o R hr
  have hc' := zero_lt_one.trans_le hC
  refine ⟨(∑' B, p B)*C,c,mul_nonneg (tsum_nonneg hp.nn) hc'.le,hc,?_⟩
  intro n
  have ht := hp.summable.mul_right (C * exp (-c*n))
  have he (B : ℕ) : p B * rejected M J R o r B n ≤ p B * (C * exp (-c*n)) := by
    refine mul_le_mul_of_nonneg_left ?_ (hp.nn B)
    rw [rejected,div_le_iff₀ (pow_pos M.eigen.pos n)]
    exact (h B n).trans_eq (by ring)
  have hn (B : ℕ) : 0 ≤ p B * rejected M J R o r B n :=
    mul_nonneg (hp.nn _) (div_nonneg (M.mass_nn ..) (pow_pos M.eigen.pos _).le)
  refine ⟨tsum_nonneg hn,?_⟩
  rw [mul_assoc,←tsum_mul_right]
  exact (Summable.of_nonneg_of_le hn he ht).tsum_le_tsum he ht

theorem mixture (hp : Formation p κ γ) (n : ℕ) :
    mix p (rejected M J R o r) n + mix p (frequent M J R o r) n =
      mix p (normalized M R o) n := by
  have h := hp.finite (service M R o) n
  have hd (B : ℕ) : 0 ≤ p B * rejected M J R o r B n :=
    mul_nonneg (hp.nn _) (div_nonneg (M.mass_nn ..) (pow_pos M.eigen.pos _).le)
  have hf (B : ℕ) : 0 ≤ p B * frequent M J R o r B n :=
    mul_nonneg (hp.nn _) (div_nonneg (M.mass_nn ..) (pow_pos M.eigen.pos _).le)
  have hs (B : ℕ) : p B * rejected M J R o r B n + p B * frequent M J R o r B n =
      p B * normalized M R o B n := by rw [←mul_add,split]
  rw [mix,mix,mix,←(Summable.of_nonneg_of_le hd (fun B => by linarith [hf B,hs B]) h).tsum_add
    (Summable.of_nonneg_of_le hf (fun B => by linarith [hd B,hs B]) h)]
  exact tsum_congr hs

end RenewableSelfRevision.Tenure
