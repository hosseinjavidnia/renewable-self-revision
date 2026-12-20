import RenewableSelfRevision.Ensemble.Band

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

/-- F can encode a tested history with no monotonicity in capacity.
Upper and lower reference experiments can differ. The lower product
is needed only at relatively small capacities and may cost M+1. -/
structure Span (F G U : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ M n, 0 ≤ F M n
  hi : ∃ C > (0:ℝ), ∀ M n, F M n ≤ C*U (max M 1) n
  lo : ∃ c > (0:ℝ), ∃ k M₀ n₀ : ℕ, ∀ M n, M₀ ≤ M → n₀ ≤ n → k*M ≤ n →
    c*G M n ≤ ((M:ℝ)+1)*F M n

variable {F G U : ℕ → ℕ → ℝ} {p v : ℕ → ℝ} {κ γ : ℝ} (H : Span F G U)

include H

theorem Span.service (hu : Service U) : Service F := by
  obtain ⟨C,hC,h⟩ := H.hi
  obtain ⟨D,hD,he⟩ := hu.bounded
  exact ⟨H.nn,C*D,mul_pos hC hD,fun M n => (h M n).trans
    (mul_le_mul_of_nonneg_left (he _ _) hC.le)⟩

theorem Span.upper (P : Formation p κ γ) (hu : Service U) {ε d : ℝ} {w : ℕ → ℝ}
    (h : Upper (outsideMass p U v ε) w d) : Upper (outsideMass p F v ε) w d := by
  obtain ⟨C,hC,hc⟩ := H.hi
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hd] with n hn
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hC.le)
  unfold outsideMass selected
  rw [←tsum_mul_left]
  refine ((P.finite (H.service hu) n).indicator _).tsum_le_tsum (fun M => ?_)
    (((P.finite hu n).indicator _).mul_left _)
  by_cases hm : M ∈ outside v ε n
  · rw [indicator_of_mem hm,indicator_of_mem hm,mul_left_comm C]
    rcases Nat.eq_zero_or_pos M with rfl|hp
    · simp [P.zero]
    exact mul_le_mul_of_nonneg_left
      (by simpa [max_eq_left (show 1 ≤ M from hp)] using hc M n) (P.nn M)
  simp [hm]

omit H in
theorem overhead (hg : 0 < γ) (hv : Tendsto v atTop atTop)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => log ((pick v x n:ℝ)+1)/v n^γ) atTop (𝓝 0) := by
  have hh := (pick_limit hv hx).add (hv.const_div_atTop 1)
  simp only [←add_div,add_zero] at hh
  have he := (isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp (pick_grows hv hx)))
  have ht := he.mul (hh.rpow_const (Or.inr hg.le))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,div_rpow (by positivity : 0 ≤ (pick v x n:ℝ)+1) hn.le]
  have hw := rpow_pos_of_pos (by positivity : 0 < (pick v x n:ℝ)+1) γ
  field_simp

theorem Span.lower (P : Formation p κ γ) (hu : Service U) (hv : Tendsto v atTop atTop)
    (hs : Tendsto (fun n => v n/(n:ℝ)) atTop (𝓝 0))
    {x c d q : ℝ} (hx : 0 < x) (hc : 0 < c)
    {f : ℕ → ℝ} (hL : ∀ᶠ n in atTop, c * exp (-f n) ≤ G (pick v x n) n)
    (ht : Tendsto (fun n => f n/v n^γ) atTop (𝓝 d)) (hq : κ*x^γ+d < q) :
    Lower (mix p F) (fun n => v n ^ γ) q := by
  obtain ⟨a,ha,k,M₀,n₀,h⟩ := H.lo
  have he := (pick_limit hv hx).mul hs
  rw [mul_zero] at he
  have hh := (he.const_mul (k:ℝ))
  rw [mul_zero] at hh
  have ht' := ht.add (overhead P.shape hv hx)
  simp only [←add_div,add_zero] at ht'
  apply P.lower (H.service hu) hv hx (mul_pos ha hc) _ ht' hq
  filter_upwards [hL,hh.eventually_lt_const one_pos,
    (pick_grows hv hx).eventually (eventually_ge_atTop M₀),
    eventually_ge_atTop n₀,hv.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with n hl hh' hM hn hp hn'
  have hi : k*pick v x n ≤ n := by
    rw [←mul_div_assoc,div_mul_cancel₀ _ hp.ne',←mul_div_assoc,div_lt_one (by positivity)] at hh'
    exact_mod_cast hh'.le
  rw [neg_add,Real.exp_add,Real.exp_neg (log _),exp_log (by positivity),
    ←mul_assoc,←div_eq_mul_inv,div_le_iff₀' (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl ha.le).trans (h _ _ hM hn hi)
end RenewableSelfRevision.Ensemble.Profiles
