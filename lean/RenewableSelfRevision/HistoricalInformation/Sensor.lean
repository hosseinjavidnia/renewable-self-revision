import RenewableSelfRevision.Response.Binomial

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set Finset RenewableSelfRevision.Response.Cycles
open scoped Classical

variable {p a b : ℝ} {n k : ℕ}

def reject (n k : ℕ) : ℝ := if 2*k < n then 1 else if n < 2*k then 0 else 1/2
def risk (n : ℕ) (p : ℝ) : ℝ := ∑ k ∈ range (n+1), mass p n k * reject n k

theorem symmetry (S : Finset (Fin n)) :
    weight (1-p) S = weight p Sᶜ ∧ 1-reject n S.card = reject n Sᶜ.card := by
  have hc : S.card ≤ n := by simpa using card_le_univ S
  unfold weight atom reject
  rw [card_compl,Fintype.card_fin,Nat.sub_sub_self hc,sub_sub_cancel,mul_comm]
  refine ⟨rfl,?_⟩
  split_ifs <;>first | norm_num1;done | omega

theorem majority (hp : 1/2 ≤ p) (hu : p ≤ 1) (hw : k ≤ n-k) :
    atom p n k ≤ atom (1-p) n k := by
  have hh : 0 ≤ 1-p := by linarith
  have he : 1-p ≤ p := by linarith
  unfold atom
  rw [sub_sub_cancel,←Nat.add_sub_of_le hw,pow_add,pow_add]
  have h := pow_le_pow_left₀ hh he (n-k-k)
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ p^k*(1-p)^k by positivity)
  linarith

theorem optimal_bit (hp : 1/2 ≤ p) (hu : p ≤ 1) (S : Finset (Fin n))
    (ha : a ∈ Icc (0:ℝ) 1) :
    weight p S * reject n S.card + weight (1-p) S * (1-reject n S.card) ≤
      weight p S * a + weight (1-p) S * (1-a) := by
  have hc : S.card ≤ n := by simpa using card_le_univ S
  have hl (h : 2*S.card ≤ n) : weight p S ≤ weight (1-p) S :=
    majority hp hu (by omega)
  have hr (h : n ≤ 2*S.card) : weight (1-p) S ≤ weight p S := by
    obtain ⟨hx,_⟩ := symmetry (p:=p) S
    rw [hx,←show weight (1-p) Sᶜ = weight p S by rw [(symmetry Sᶜ).1,compl_compl]]
    have hw : Sᶜ.card = n-S.card := by rw [card_compl,Fintype.card_fin]
    exact majority hp hu (by omega)
  unfold reject
  split_ifs with h h'
  · linarith [mul_nonneg (sub_nonneg.mpr (hl h.le)) (sub_nonneg.mpr ha.2)]
  · linarith [mul_nonneg (sub_nonneg.mpr (hr h'.le)) ha.1]
  · rw [le_antisymm (hl (by omega)) (hr (by omega))]
    apply le_of_eq;ring

theorem equalize (p : ℝ) (n : ℕ) :
    (∑ S : Finset (Fin n), weight p S * reject n S.card) = risk n p ∧
    (∑ S : Finset (Fin n), weight (1-p) S * (1-reject n S.card)) = risk n p := by
  suffices hh : (∑ S : Finset (Fin n), weight p S * reject n S.card) = risk n p by
    refine ⟨hh,?_⟩
    rw [←hh]
    exact Fintype.sum_equiv (Equiv.mk (fun S : Finset (Fin n) => Sᶜ)
      (fun S => Sᶜ) compl_compl compl_compl) _ _ fun S => by
        rw [(symmetry (p:=p) S).1,(symmetry (p:=p) S).2];rfl
  have he : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by ext; simp
  rw [he,sum_powerset,card_univ,Fintype.card_fin,risk]
  apply sum_congr rfl
  intro i _
  simpa [nsmul_eq_mul,weight,mass,mul_comm,mul_left_comm,mul_assoc] using
    sum_powersetCard i (Finset.univ : Finset (Fin n)) (fun k => atom p n k*reject n k)

theorem minimax (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (A : Finset (Fin n) → ℝ) (ha : ∀ S, A S ∈ Icc (0:ℝ) 1) :
    risk n p ≤ max (∑ S,weight p S*A S) (∑ S,weight (1-p) S*(1-A S)) := by
  have hh := sum_le_sum (s:=univ) fun S _ => optimal_bit hp hu S (ha S)
  rw [sum_add_distrib,sum_add_distrib,(equalize p n).1,(equalize p n).2] at hh
  exact le_max_iff.mpr (by by_contra! h;linarith [h.1,h.2])

end RenewableSelfRevision.HistoricalInformation
