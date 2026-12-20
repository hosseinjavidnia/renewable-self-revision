import RenewableSelfRevision.ReadoutAudit.Granted
import RenewableSelfRevision.Ensemble.Dominance

open Set Real Matrix Finset RenewableSelfRevision.Hardware.Bearing RenewableSelfRevision.Ensemble
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

variable {b u v q : ℝ}

/-- Losing a unit without using it is allowed even before the last demand.
Without any receipts the full-start upper factor has only one possible gain. -/
theorem no_receipt (hb : b ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ≤ 1) (n : ℕ) :
    runs b u v 0 n false = b^n ∧ runs b u v 0 n true ≤ b^(n-1) := by
  induction n with
  | zero => simp [runs]
  | succ n ih =>
    obtain ⟨hl,hh⟩ := advance (b:=b) (u:=u) (v:=v) (q:=0) n
    rw [hl,hh,mean,ih.1]
    simp only [sub_zero,one_mul,zero_mul,add_zero,Nat.add_sub_cancel]
    refine ⟨(pow_succ' b n).symm,?_⟩
    have hg : b*b^(n-1) ≤ b^n := by
      rw [←pow_succ']
      exact pow_le_pow_of_le_one hb.1 hb.2 (by omega)
    have h := (mul_le_mul_of_nonneg_left ih.2 hb.1).trans hg
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left hv (mul_nonneg hu.1 (pow_nonneg hb.1 n))]

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
    {l D : ℝ}

def Rows (K : Matrix S S ℝ) (stock : S → Bool) (b u v q : ℝ) :=
  ∀ i, Grant b u v q (stock i) (∑ j, K i j) (∑ j, if stock j then K i j else 0)

theorem power (nn : NN K) (hn : 0 ≤ ν) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1)
    (hd : b < D) (hq : q ∈ Ioo (0:ℝ) 1) {stock : S → Bool}
    (h : Rows K stock b u D q) :
    ∃ B > (0:ℝ), ∀ n, survival K ν n ≤ B * one_factor b u D q^n := by
  obtain ⟨_,C,_,hc,he⟩ := scalar hb hu hd hq
  have hr := hb.trans (one_gap hb hu hd hq).1
  have hv : 0 ≤ ∑ i, ν i := sum_nonneg fun i _ => hn i
  refine ⟨(1+∑ i, ν i)*C,by positivity,fun n => ?_⟩
  have hstep (n : ℕ) (i : S) :
      ((K^(n+1)) *ᵥ 1) i ≤ ∑ j, K i j * ((K^n) *ᵥ 1) j := by
    rw [pow_succ',←mulVec_mulVec]
    exact le_rfl
  have hp := policy (fun n => K^n *ᵥ 1) stock (fun _ i j => K i j) (fun _ _ j => j)
    hb.le (Ioo_subset_Icc_self hu) hd.le (Ioo_subset_Icc_self hq)
    (by simp) (fun _ => nn) (fun _ => h) hstep n
  rw [mul_assoc,add_mul,one_mul,sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((hp i).trans (he n _).2) (hn i)

/-- The all-layout order uses every surviving physical state, including
surviving obstructions from which future pellets may be lost. -/
theorem spectral {O : Type*} [Fintype O] [DecidableEq O]
    (M : Machine O b u q l D) (nn : NN K) (hn : 0 ≤ ν)
    {stock : S → Bool} (h : Rows K stock b u D q)
    (ha : ∀ n, M.returns n ≤ survival K ν n) :
    M.rate ≤ peak K ν ∧ peak K ν ≤ one_factor b u D q ∧
    (M.rate = peak K ν → M.degree ≤ exponent K ν) ∧
    (peak K ν = one_factor b u D q → exponent K ν = 0) := by
  have hr := M.hb.trans (M.profitable.1.trans_le M.profitable.2.1)
  have hk : 0 < peak K ν := by
    refine lt_of_le_of_ne (peak_nn ..) fun hz => ?_
    have he := (M.paid.pos hr _).trans_le (ha (Fintype.card S))
    rw [zero_peak nn hn hz.symm _ le_rfl] at he
    exact lt_irrefl _ he
  have hg := powered_order nn hn hk
  have hj := included hr hk M.paid hg ha
  obtain ⟨B,hB,hb'⟩ := power nn hn M.hb M.hu
    (M.hl.trans_le (M.rates.1.trans M.rates.2)) M.hq h
  have hu := hr.trans_le M.profitable.2.2.1
  have hw : powerBounds (fun n => B * one_factor b u D q^n)
      (one_factor b u D q) 0 :=
    ⟨B,B,hB,hB,fun _ => by simp⟩
  have h' := included hk hu hg hw hb'
  exact ⟨hj.1,h'.1,hj.2,fun e => Nat.eq_zero_of_le_zero (h'.2 e)⟩

end RenewableSelfRevision.ReadoutAudit
