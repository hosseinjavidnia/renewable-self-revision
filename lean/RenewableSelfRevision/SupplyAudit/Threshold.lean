import RenewableSelfRevision.SupplyAudit.Tail
noncomputable section
namespace RenewableSelfRevision.Supply.Marks
open Finset Matrix Relation Sparse Set Ensemble Filter Topology
open scoped Classical
variable {S T I A : Type} [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]
  [Fintype I] [Fintype A] {W : Matrix S S ℝ} {ν : S → ℝ}
  {E : Matrix S T ℝ} {J : Matrix T T ℝ} {b z r s c κ : ℝ}

open Real

theorem admissible {d L : ℝ} (hd : 0 < d) (hL : d < L) (hz : z ∈ Ioo (0:ℝ) 1)
    (hk : κ ∈ Ioo (0:ℝ) (log (L/d)/(-log z))) :
    ∃ c r : ℝ, 0 < c ∧ d < r ∧ c*r < L ∧ ∀ n : ℕ, 1 ≤ c^n*z^⌊κ*n⌋₊ := by
  let c := exp (κ*(-log z))
  have hc : 0 < c := exp_pos _
  have hn := log_neg hz.1 hz.2
  have hh : c*d < L := by
    have hu := (lt_div_iff₀ (neg_pos.mpr hn)).mp hk.2
    exact (lt_div_iff₀ hd).mp ((exp_lt_exp.mpr hu).trans_eq (exp_log (div_pos (hd.trans hL) hd)))
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀' hc).mpr hh)
  refine ⟨c,r,hc,hr,(lt_div_iff₀' hc).mp hr',fun n => ?_⟩
  have ht := Nat.floor_le (mul_nonneg hk.1.le (Nat.cast_nonneg n))
  rw [←log_nonneg_iff (mul_pos (pow_pos hc _) (pow_pos hz.1 _)),log_mul
    (pow_pos hc _).ne' (pow_pos hz.1 _).ne',log_pow,log_pow,show log c = _ from log_exp _]
  linarith only [mul_le_mul_of_nonpos_right ht hn.le]

theorem service_tail (P : Marked I A) {x : I → S ⊕ T} {ξ : I → ℝ}
    (hw : P.projects x z (fromBlocks W E 0 J)) (hz : z ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hen : ∀ F, ξ ⬝ᵥ (F ∘ x) = ν ⬝ᵥ (F ∘ Sum.inl))
    (nn : NN W) (hn : positive E) (hj : NN J) (hb : 0 < b)
    (hd : J *ᵥ 1 ≤ b • (1:T → ℝ)) (he : E *ᵥ 1 ≤ 1) (hν : 0 ≤ ν)
    {L : ℝ} (hr : peak W ν < L) (ha : b < L)
    (hk : κ ∈ Ioo (0:ℝ) (log (L/max b (peak W ν))/(-log z))) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ t < L ∧
      ∀ n : ℕ, ξ ⬝ᵥ rare P n ⌊κ*n⌋₊ ≤ C*t^n := by
  obtain ⟨c,r,hc,hr',hl,hm⟩ := admissible (hb.trans_le (le_max_left _ _))
    (max_lt ha hr) hz hk
  obtain ⟨hc',hc''⟩ := max_lt_iff.mp hr'
  obtain ⟨C,hC,h⟩ := few P hw ⟨hz.1,hz.2.le⟩ hξ hen nn hn hj hb hd he hν hc'' hc' hc.le
    (fun n => ⌊κ*n⌋₊) hm
  exact ⟨C,c*r,hC,mul_pos hc (hb.trans hc'),hl,h⟩

theorem proportion {a C L : ℝ} (R T : ℕ → ℝ) (ha : 0 < a) (hC : 0 < C)
    (hr : 0 < r) (ht : r < L) (hR : ∀ n, R n ≤ C*r^n) (hT : ∀ n, a*L^n ≤ T n) (n : ℕ) :
    R n / T n ≤ (C/a)*(r/L)^n := by
  have hl := hr.trans ht
  rw [div_pow,div_mul_div_comm]
  exact div_le_div₀ (mul_pos hC (pow_pos hr n)).le (hR n) (mul_pos ha (pow_pos hl n)) (hT n)

end RenewableSelfRevision.Supply.Marks
