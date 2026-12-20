import RenewableSelfRevision.SupplyAudit.Envelope

noncomputable section
namespace RenewableSelfRevision.Supply.Envelope
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ)
  (hp : ∀ i a j, 0 ≤ P i a j)

def run : ℕ → S → ℝ
  | 0 => 1
  | n+1 => best P (run n)

def total (n : ℕ) := ∑ i, run P n i

include hp

theorem stationary_le (f : S → A) (n : ℕ) :
    survival (select P f) 1 n ≤ total P n := by
  have hh : (select P f)^n *ᵥ 1 ≤ run P n := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [pow_succ',←mulVec_mulVec,run]
      exact (monotone_vec (nn P hp f) ih).trans (choice_le _ _ _)
  simpa [survival,dotProduct] using sum_le_sum (s:=univ) (fun i _ => hh i)

theorem bound {d : ℝ} (hr : ∀ f, rho (select P f) < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, total P n ≤ C*d^n := by
  obtain ⟨v,hv,ha⟩ := common P hp hr
  have hd := (peak_nn _ _).trans_lt (hr (fun _ => Classical.arbitrary A))
  obtain ⟨c,hc,hi⟩ := finite_ratio (fun _ => 1) hv
  have he (n : ℕ) : run P n ≤ (c*d^n) • v := by
    induction n with
    | zero =>
      rw [run,pow_zero,mul_one]
      exact hi
    | succ n ih =>
      rw [run,pow_succ,←mul_assoc, MulAction.mul_smul]
      obtain ⟨f,hf⟩ := choose_table P (run P n)
      rw [hf]
      refine (monotone_vec (nn P hp f) ih).trans ?_
      rw [mulVec_smul]
      exact fun i => mul_le_mul_of_nonneg_left ((choice_le P f v i).trans (ha i))
        (by positivity)
  have hh : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (hv i).le
  refine ⟨1+c*(∑ i, v i),by positivity,fun n => ?_⟩
  refine (sum_le_sum (s:=univ) (fun i _ => he n i)).trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  linarith only [pow_nonneg hd.le n]

theorem growth :
    ∃ f : S → A, (∀ g, rho (select P g) ≤ rho (select P f)) ∧
      Tendsto (fun n : ℕ => total P n ^ (1/(n:ℝ))) atTop (𝓝 (rho (select P f))) := by
  obtain ⟨f,_,hf⟩ := exists_max_image univ (fun f => rho (select P f)) univ_nonempty
  have small (g) := hf g (mem_univ _)
  have hn := survival_nn (nn P hp f) (zero_le_one : (0:S → ℝ) ≤ 1)
  refine ⟨f,small,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have hh := roots (nn P hp f) (zero_le_one : (0:S → ℝ) ≤ 1)
    filter_upwards [hh.eventually_const_lt hb] with n he
    exact he.trans_le (Real.rpow_le_rpow (hn n) (stationary_le P hp f n) (by positivity))
  intro b hb
  obtain ⟨d,h₁,h₂⟩ := exists_between hb
  obtain ⟨C,hC,h⟩ := bound P hp (d:=d) (fun g => (small g).trans_lt h₁)
  have hd := (peak_nn _ _).trans h₁.le
  filter_upwards [(Perron.Block.root_geometric hC hd).eventually_lt_const h₂] with n he
  exact lt_of_le_of_lt (Real.rpow_le_rpow ((hn n).trans (stationary_le P hp f n)) (h n)
    (by positivity)) he

end RenewableSelfRevision.Supply.Envelope
