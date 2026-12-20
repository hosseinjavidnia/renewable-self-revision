import RenewableSelfRevision.SupplyAudit.BinomialTail

noncomputable section
namespace RenewableSelfRevision.Supply.Orbit
open Finset Matrix Sparse PowerSeries Filter Topology
open scoped Classical

theorem expand {k : ℕ} {f : ℝ⟦X⟧} {c : ℝ}
    (hf : small (coeffs f)) (h : pole k f c) :
    ∃ a : ℕ → ℝ, fast (fun n => coeffs f n - part a k n) ∧
      ∀ j, k = j+1 → a j = c := by
  induction k generalizing f with
  | zero =>
    have hu := decay hf (pole.init.mp h).summable.tendsto_atTop_zero
    exact ⟨0,by simpa [part],by simp⟩
  | succ k ih =>
    have hg : pole k ((1-X)*f) c := by
      unfold pole at h ⊢
      rwa [pow_succ,mul_assoc] at h
    obtain ⟨a,ha,hh⟩ := ih (difference hf) hg
    let b := ∑' n, (coeffs ((1-X)*f) n - part a k n)
    refine ⟨extend a b,extend_fast ha,?_⟩
    rintro (_|j) he
    · have hk : k = 0 := by omega
      subst k
      simp only [extend,b,part,range_zero,sum_empty,sub_zero]
      exact (pole.init.mp hg).tsum_eq
    · exact hh j (by omega)

def principalPart (a : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range k, C (a j) * (invOneSubPow ℝ (j+1)).val

theorem read_part (a : ℕ → ℝ) (k n : ℕ) :
    coeff n (principalPart a k) = part a k n := by
  rw [principalPart,map_sum,part]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,Nat.add_comm]

variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}

theorem per_residue (nn : NN K) (hr : 0 < rootprice K ν) (t : ℕ) :
    ∃ a : ℕ → ℝ, a (exponent K ν) = principal K ν t ∧
      fast (fun n => coeff n (age K ν t - principalPart a (chain K ν))) ∧
      fast (fun n => survival K ν (periodLcm K ν*n+t)/rootprice K ν^(periodLcm K ν*n+t)
        - part a (chain K ν) n) := by
  obtain ⟨c,hc⟩ := signed_age nn hr t
  obtain ⟨a,ha,hh⟩ := expand (finite_rank K ν t) hc
  have he : chain K ν = exponent K ν + 1 := by
    have := chain_positive hr
    unfold exponent
    omega
  refine ⟨a,(hh _ he).trans (HasSum.tsum_eq hc).symm,?_,?_⟩
  · simpa only [map_sub,read_part,coeffs] using ha
  · simpa only [coeffs,age_coeff] using ha
end RenewableSelfRevision.Supply.Orbit
