import RenewableSelfRevision.Entry.Central

/-! Strict exponential superiority, including classes with no admissible
flow. The strict comparison cannot hold between two empty events. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph Upper
open scoped Topology Classical
variable {Ω X : Type*} {S E : Ω → Type*} [∀ ω, Fintype (E ω)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Ω]

namespace Campaign
variable (P : Campaign S E X) (C : Set X)

theorem nonnegative (ε : ℝ) (n : ℕ) : 0 ≤ P.Z C ε n :=
  sum_nonneg fun ω _ => mul_nonneg (P.positive ω n).le ((P.ticket ω).mass_nn C ε n)

variable [∀ ω, Fintype (S ω)] (M a : ℕ)

theorem absent (hc : IsClosed C) (h : P.scores C M a = ∅) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a → P.Z C ε n = 0 := by
  have hh (ω : Ω) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Nat.ModEq M n a →
      (P.ticket ω).mass C ε n = 0 := by
    let T := P.ticket ω
    have hu : ∀ x, T.allowed M a C x → False := by
      intro x hx
      have hh := (P.mem_scores C M a).mpr ⟨ω,x,hx,rfl⟩
      rw [h] at hh
      exact hh
    obtain ⟨r,hr⟩ := (isCompact_Icc (a := (0 : E ω → ℝ)) (b := 1)).bddBelow_image
      T.graph.entropy_continuous.continuousOn
    obtain ⟨d,hd,hu'⟩ := T.uniform_entropy M a C hc (b := r) (fun x hx => (hu x hx).elim)
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hd))]
      with ε he
    filter_upwards [eventually_gt_atTop 0,(ht.const_div_atTop 1).eventually_lt_const hd,
      (ht.const_div_atTop ‖T.bill‖).eventually_lt_const (half_pos hd)] with n hn h1 h2 ha
    apply le_antisymm _ (T.mass_nn C ε n)
    by_contra! hpos
    obtain ⟨w,hw,hv,ha'⟩ := (T.mass_pos C ε n).mp hpos
    have hh := T.near_freq M a C he.le n hn ha h1.le h2.le w
      (T.mem_words.mpr ⟨hw,hv,ha'⟩)
    exact (hu' _ hh).not_ge (hr ⟨_,hh.1.box,rfl⟩)
  filter_upwards [eventually_all.mpr hh] with ε he
  filter_upwards [eventually_all.mpr he] with n hn ha
  exact sum_eq_zero fun ω _ => by rw [hn ω ha,mul_zero]

variable {Ω' : Type*} [Fintype Ω'] {S' E' : Ω' → Type*}
    [∀ ω, Fintype (S' ω)] [∀ ω, Fintype (E' ω)]
    (Q : Campaign S' E' X) (u : ℕ → ℕ)

theorem strict (hc : IsClosed C) (hm : ∀ ω, Divisible (S ω) M)
    (hm' : ∀ ω, Divisible (S' ω) M)
    (hu : Tendsto u atTop atTop) (ha : ∀ᶠ k in atTop, Nat.ModEq M (u k) a) :
    P.best C M a < Q.best C M a ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
        exp (u k*δ) * P.Z C ε (u k) < Q.Z C ε (u k) := by
  constructor
  · intro h
    obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real h
    obtain ⟨t,ht,ht'⟩ := EReal.exists_between_coe_real hs'
    have hst := EReal.coe_lt_coe_iff.mp ht
    refine ⟨(t-s)/2,by linarith,?_⟩
    filter_upwards [P.upper_estimate C M a hc hs,self_mem_nhdsWithin] with ε hε he
    filter_upwards [hu.eventually hε,hu.eventually (Q.lower_estimate C M a hm' ht' he),
      ha,hu.eventually (eventually_gt_atTop 0)] with k hP hQ h hk
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hP h) (exp_pos _).le) ?_
    rw [←exp_add,←mul_add]
    exact lt_of_lt_of_le (exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (by linarith) (by positivity : (0:ℝ) < u k))) (hQ h)
  · rintro ⟨δ,hd,h⟩
    rcases Q.maximum C M a hc with h0|⟨ω,x,_,hq⟩
    · obtain ⟨ε,hε,hz⟩ := (h.and (Q.absent C M a hc h0.1)).exists
      obtain ⟨k,hk,hz',ha'⟩ := (hε.and ((hu.eventually hz).and ha)).exists
      rw [hz' ha'] at hk
      exact (hk.not_ge (mul_nonneg (exp_pos _).le (P.nonnegative ..))).elim
    by_contra! hh
    let q := (Q.ticket ω).graph.entropy x - Q.beta ω
    have hq' : Q.best C M a < ((q+δ/3:ℝ):EReal) := by
      rw [hq]
      exact EReal.coe_lt_coe (lt_add_of_pos_right _ (by positivity))
    have hp : ((q-δ/3:ℝ):EReal) < P.best C M a := by
      refine lt_of_lt_of_le ?_ hh
      rw [hq]
      exact EReal.coe_lt_coe (sub_lt_self _ (by positivity))
    obtain ⟨ε,hε,hu',he⟩ := (h.and ((Q.upper_estimate C M a hc hq').and
      self_mem_nhdsWithin)).exists
    obtain ⟨k,hk,h1,h2,h3,h4⟩ := (hε.and ((hu.eventually hu').and
      ((hu.eventually (P.lower_estimate C M a hm hp he)).and
      (ha.and (hu.eventually (eventually_gt_atTop 0)))))).exists
    have h5 := (mul_le_mul_of_nonneg_left (h2 h3) (exp_pos _).le).trans_lt (hk.trans_le (h1 h3))
    rw [←exp_add,←mul_add,exp_lt_exp] at h5
    have h6 := (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < u k)).mp h5
    linarith

end Campaign
end RenewableSelfRevision.Entry
