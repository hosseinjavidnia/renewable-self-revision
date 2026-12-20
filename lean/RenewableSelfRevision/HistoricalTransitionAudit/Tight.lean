import RenewableSelfRevision.HistoricalDynamics.Information

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Fano
open Real Finset
open scoped Classical

variable {S : Type*} [Fintype S] {e : ℝ} {n : ℕ}

def posterior (e : ℝ) (i j : S) :=
  if i=j then 1-e else e/((Fintype.card S:ℝ)-1)

theorem spread (d : ℝ) (hd : 0<d) (e : ℝ) :
    d * negMulLog (e/d) = negMulLog e + e * log d := by
  rw [div_eq_mul_inv,negMulLog_mul]
  simp only [negMulLog_def,log_inv]
  field_simp

theorem symmetric (hn : 2≤n) (hc : Fintype.card S=n)
    (h : 0≤e) (hu : e≤1) (i : S) :
    (∀ j,0≤posterior e i j) ∧ posterior e i i=1-e ∧
    ∑ j,posterior e i j=1 ∧ ∑ j,posterior e j i=1 ∧
    ∑ j,negMulLog (posterior e i j)=qaryEntropy n e := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n from hn))
  have hk : ((univ.erase i).card:ℝ) = (n:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,hc,Nat.cast_sub (by omega)]
    simp
  have ht (j : S) (hj : j∈univ.erase i) :
      posterior e i j=e/((n:ℝ)-1) := by simp [posterior,Ne.symm (mem_erase.mp hj).1,hc]
  have hs : ∑ j,posterior e i j=1 := by
    rw [←sum_erase_add _ _ (mem_univ i),sum_congr rfl ht,sum_const,nsmul_eq_mul,hk,
      mul_div_cancel₀ _ hd.ne']
    simp [posterior]
  refine ⟨?_,by simp [posterior],hs,?_,?_⟩
  · intro j
    unfold posterior
    rw [hc]
    split
    · exact sub_nonneg.mpr hu
    exact div_nonneg h hd.le
  · exact (sum_congr rfl (fun j _ => show posterior e j i=posterior e i j from
      by simp [posterior,eq_comm])).trans hs
  rw [←sum_erase_add _ _ (mem_univ i),
    sum_congr rfl (fun j hj => congrArg negMulLog (ht j hj)),
    sum_const,nsmul_eq_mul,hk,spread _ hd,
    qaryEntropy,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [posterior,if_true]
  push_cast
  ring

end RenewableSelfRevision.HistoricalTransitionAudit.Fano
