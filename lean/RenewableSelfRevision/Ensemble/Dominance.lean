import RenewableSelfRevision.Ensemble.Selected

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

/-- Two nested positive streams are ordered by rate, then by
polynomial degree if tied. -/
theorem included {f g : ℕ → ℝ} {r s : ℝ} {k j : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hf : powerBounds f r k) (hg : powerBounds g s j)
    (h : ∀ n, f n ≤ g n) : r ≤ s ∧ (r = s → k ≤ j) := by
  obtain ⟨c,_,hc,_,hl⟩ := hf
  obtain ⟨_,C,_,hC,hu⟩ := hg
  have he (n : ℕ) := (hl n).1.trans ((h n).trans (hu n).2)
  constructor
  · by_contra! h'
    obtain ⟨n,hn⟩ := (power_gap j hs.le h' (C:=C) hc).exists
    exact hn.not_ge ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp))) (pow_pos hr n).le).trans (he n))
  rintro rfl
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
  have hc' : C < c*(1+(n:ℝ)) := by linarith [(div_lt_iff₀ hc).mp hn]
  have hi := (mul_le_mul_iff_left₀ (pow_pos hr n)).mp (he n)
  have hk := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ 1+n) (show j+1 ≤ k by omega)
  rw [pow_succ'] at hk
  linarith [mul_le_mul_of_nonneg_left hk hc.le,mul_lt_mul_of_pos_right hc'
    (show (0:ℝ) < (1+n:ℝ)^j by positivity)]

theorem beats {f : ℕ → ℝ} {b r : ℝ} {k : ℕ} (hb : 0 ≤ b) (hr : b < r)
    (hf : comparable f (comparisonTerm k r)) (C : ℝ) :
    ∀ᶠ n in atTop, C*b^n < f n := by
  obtain ⟨c,_,hc,_,h⟩ := hf
  filter_upwards [h,power_gap 0 hb hr (C:=C) hc] with n hn he
  rw [pow_zero,mul_one] at he
  exact he.trans_le ((mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pow_pos (hb.trans_lt hr) n).le
      (one_le_pow₀ (by simp))) hc.le).trans hn.1)

theorem vanishes {f : ℕ → ℝ} {r : ℝ} {k : ℕ}
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hf : comparable f (comparisonTerm k r)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,h⟩ := hf
  exact squeeze_zero' (h.mono fun n hn =>
    (mul_pos hc (term_pos hr.1 k n)).le.trans hn.1) (h.mono fun _ hn => hn.2)
    (by simpa [comparisonTerm] using (poly_tilt k hr.1.le hr.2).const_mul C)

variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
    {b u q l D : ℝ}

theorem lawful_power (hn : 0 ≤ ν) (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hd : b < D) (hq : q ∈ Set.Ioo (0:ℝ) 1) (stock : S → Bool)
    (h : Allowed (fun n => K^n *ᵥ 1) stock b u D q) :
    ∃ B > (0:ℝ), ∀ n, survival K ν n ≤ B * one_factor b u D q^n := by
  obtain ⟨_,C,_,hc,he⟩ := scalar hb hu hd hq
  have hr := hb.trans (one_gap hb hu hd hq).1
  have hv : 0 ≤ ∑ i, ν i := sum_nonneg fun i _ => hn i
  refine ⟨(1+∑ i, ν i)*C,by positivity,fun n => ?_⟩
  rw [mul_assoc,add_mul,one_mul,sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((upper_policy hb.le (Ioo_subset_Icc_self hu) hd.le
      (Ioo_subset_Icc_self hq) h n i).1.trans (he n _).2) (hn i)

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-- Comparison is on the physical laws at any one positive prior.
V retains the verified history. O follows operative returns and then
allows a passive tail. K also keeps malformed and unverified programs. -/
theorem rates (T : Machine V b u q l D) (R : Machine O b u q l D)
    (nn : NN K) (hn : 0 ≤ ν) (w : S → Bool)
    (h : Allowed (fun n => K^n *ᵥ 1) w b u D q) (P : ℕ → ℝ)
    (hl : ∀ n, R.returns n ≤ P n)
    (ht : ∀ n, P n ≤ R.returns n + Supply.exits b R.returns n)
    (hv : ∀ n, T.returns n ≤ P n) (ha : ∀ n, P n ≤ survival K ν n) :
    b < one_factor b u l q ∧ one_factor b u l q ≤ T.rate ∧ T.rate ≤ R.rate ∧
    R.rate ≤ peak K ν ∧ peak K ν ≤ one_factor b u D q ∧ one_factor b u D q < 1 ∧
    (T.rate = R.rate → T.degree ≤ R.degree) ∧
    (R.rate = peak K ν → R.degree ≤ exponent K ν) ∧
    (peak K ν = one_factor b u D q → exponent K ν = 0) := by
  have hr := T.hb.trans (T.profitable.1.trans_le T.profitable.2.1)
  have ho := T.hb.trans (R.profitable.1.trans_le R.profitable.2.1)
  have hp := R.primary hl ht
  have hi := included hr ho T.paid hp hv
  have hk : 0 < peak K ν := by
    refine lt_of_le_of_ne (peak_nn ..) fun hz => ?_
    have he := (hp.pos ho _).trans_le (ha (Fintype.card S))
    rw [zero_peak nn hn hz.symm _ le_rfl] at he
    exact lt_irrefl _ he
  have hg := powered_order nn hn hk
  have hj := included ho hk hp hg ha
  obtain ⟨B,hB,hb'⟩ := lawful_power hn T.hb T.hu
    (T.hl.trans_le (T.rates.1.trans T.rates.2)) T.hq w h
  have hu := hr.trans_le T.profitable.2.2.1
  have hw : powerBounds (fun n => B * one_factor b u D q^n)
      (one_factor b u D q) 0 :=
    ⟨B,B,hB,hB,fun _ => by simp⟩
  have h' := included hk hu hg hw hb'
  exact ⟨T.profitable.1,T.profitable.2.1,hi.1,hj.1,h'.1,T.profitable.2.2.2,
    hi.2,hj.2,fun e => Nat.eq_zero_of_le_zero (h'.2 e)⟩
end RenewableSelfRevision.Ensemble
