import RenewableSelfRevision.Ensemble.Causal
import RenewableSelfRevision.Ensemble.Installation
import RenewableSelfRevision.Ensemble.Catalogue

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} {ν : S → ℝ} {r : ℝ} {k : ℕ}

def scaled (w ν : S → ℝ) (a A s : ℝ) :=
  ∀ i, (a*s)*ν i ≤ w i ∧ w i ≤ (A*s)*ν i

omit [DecidableEq S] in
theorem scaled_sum {w f : S → ℝ} {a A s : ℝ} (h : scaled w ν a A s) (hf : 0 ≤ f) :
    (a*s)*(ν ⬝ᵥ f) ≤ w ⬝ᵥ f ∧ w ⬝ᵥ f ≤ (A*s)*(ν ⬝ᵥ f) := by
  simp only [dotProduct,mul_sum,←mul_assoc]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (hf i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (hf i)⟩

omit [DecidableEq S] [Fintype S] in
theorem scaled_full {w : S → ℝ} {a A s : ℝ} (h : scaled w ν a A s) :
    scaled (atFull w) (atFull ν) a A s := by
  intro i
  cases i with
  | mk i j => cases i <;> simp [atFull,h j]

/-- At fixed size the actual entry weights can vary separately at
each covered state. Constants and age cutoffs do not depend on prices. -/
def priced (ν : S → ℝ) (F : ℕ → S → ℝ) (k : ℕ) (r : ℝ) :=
  ∀ {a A : ℝ}, 0 < a → 0 < A → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n in atTop, ∀ {s : ℝ}, 0 ≤ s → ∀ {w}, scaled w ν a A s →
      w ⬝ᵥ F n ∈ Set.Icc (c*(s*comparisonTerm k r n)) (C*(s*comparisonTerm k r n))

omit [DecidableEq S] in
theorem reprice {F : ℕ → S → ℝ} (hn : ∀ n, 0 ≤ F n)
    (h : comparable (fun n => ν ⬝ᵥ F n) (comparisonTerm k r)) :
    priced ν F k r := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  intro a A ha hA
  refine ⟨a*c,A*C,mul_pos ha hc,mul_pos hA hC,?_⟩
  filter_upwards [h] with n hh
  intro s hs w hw
  have he := scaled_sum hw (hn n)
  exact ⟨(mul_mul_mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left hh.1
    (mul_nonneg ha.le hs)).trans he.1),
    he.2.trans ((mul_le_mul_of_nonneg_left hh.2 (mul_nonneg hA.le hs)).trans_eq
      (mul_mul_mul_comm ..))⟩

theorem as_comparable {f : ℕ → ℝ} (h : powerBounds f r k) :
    comparable f (comparisonTerm k r) := by
  obtain ⟨a,A,ha,hA,h⟩ := h
  exact ⟨a,A,ha,hA,Eventually.of_forall fun n => by
    simpa [comparisonTerm,mul_assoc] using h n⟩

theorem priced_kernel {K : Matrix S S ℝ} (nn : NN K) (hn : 0 ≤ ν) (hr : 0 < peak K ν) :
    priced ν (fun n => K^n *ᵥ 1) (exponent K ν) (peak K ν) :=
  reprice (fun _ => vec_nn (pow_nn nn _) (fun _ => one_pos.le))
    (as_comparable (powered_order nn hn hr))

namespace Machine
variable (M : Machine S b u q l D)

theorem purchased :
    Ensemble.priced (atFull M.ν) (fun n => slots M.K b u q ^ n *ᵥ 1) M.degree M.rate :=
  reprice (fun _ => vec_nn (pow_nn (slots_nn M.nn M.hb.le
    (Ioo_subset_Icc_self M.hu) (Ioo_subset_Icc_self M.hq)) _) (fun _ => one_pos.le))
    (as_comparable M.paid)

theorem frequent (hl : 2/3 < l) :
    ∃ m : ℕ, 0 < m ∧ Ensemble.priced (atFull M.ν)
      (fun n => Marks.enough M.trial id n (n/m)) M.degree M.rate := by
  obtain ⟨m,hm,h⟩ := M.frequency hl
  refine ⟨m,hm,reprice ?_ h⟩
  intro n i
  have he := Marks.observe_total M.trial M.ordinary n i 0 0
  simp at he
  rw [Pi.zero_apply,←he]
  refine Marks.observe_le _ _ _ _ (by intro a k; simp [fullEnd]; split_ifs <;> simp)

end Machine
end RenewableSelfRevision.Ensemble
