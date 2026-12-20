import RenewableSelfRevision.HistoricalDynamics.Information

namespace RenewableSelfRevision.HistoricalDynamics.Bayes
open Finset
variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]
  (K : S → A → O → S → ℚ)

def mass (b : S → ℚ) (a : A) (o : O) (y : S) := ∑ x, b x * K x a o y

def evidence (b : S → ℚ) (a : A) (o : O) := ∑ y, mass K b a o y

def update (b : S → ℚ) (a : A) (o : O) (y : S) := mass K b a o y / evidence K b a o

def value : ℕ → (S → ℚ) → ℚ
  | 0, _ => 1
  | n+1,b => univ.sup' univ_nonempty fun a =>
      ∑ o, evidence K b a o * value n (update K b a o)

def score : ℕ → (S → ℚ) → (List O → A) → ℚ
  | 0,_,_ => 1
  | n+1,b,π =>
    ∑ o, evidence K b (π []) o *
      score n (update K b (π []) o) (fun l => π (o::l))

omit [Fintype A] [Nonempty A] [Fintype O] in
theorem posterior {b : S → ℚ} {a : A} {o : O} (h : 0 < evidence K b a o) :
    ∑ y, update K b a o y = 1 := by
  simp only [update,← Finset.sum_div]
  exact div_self h.ne'

theorem optimum (hk : ∀ x a o y, 0 ≤ K x a o y) (n : ℕ)
    (b : S → ℚ) (hb : ∀ x, 0 ≤ b x) :
    (∀ π, score K n b π ≤ value K n b) ∧ ∃ π, score K n b π = value K n b := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => le_rfl,⟨fun _ => Classical.arbitrary _,rfl⟩⟩
  | succ n ih =>
    have hm (a : A) (o : O) (y : S) : 0 ≤ mass K b a o y :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hb x) (hk x a o y))
    have he (a : A) (o : O) : 0 ≤ evidence K b a o :=
      Finset.sum_nonneg (fun y _ => hm a o y)
    have hu (a : A) (o : O) (y : S) : 0 ≤ update K b a o y :=
      div_nonneg (hm a o y) (he a o)
    rw [value]
    constructor
    · intro π
      rw [score]
      refine le_trans ?_ (Finset.le_sup'
        (fun a => ∑ o, evidence K b a o * value K n (update K b a o)) (mem_univ (π [])))
      exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
        ((ih _ (hu _ o)).1 _) (he _ o))
    · obtain ⟨a,_,ha⟩ := univ.exists_max_image
        (fun a => ∑ o, evidence K b a o * value K n (update K b a o)) univ_nonempty
      choose π hπ using fun o => (ih _ (hu a o)).2
      refine ⟨fun l => match l with | [] => a | o::t => π o t, ?_⟩
      rw [score]
      simp only [hπ]
      exact le_antisymm (Finset.le_sup' (fun c => ∑ o, evidence K b c o * value K n (update K b c o)) (mem_univ a)) (Finset.sup'_le _ _ ha)

end RenewableSelfRevision.HistoricalDynamics.Bayes
