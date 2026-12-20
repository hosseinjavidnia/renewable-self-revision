import RenewableSelfRevision.Supply.Optimal

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw
open scoped Classical
variable {S E A J I : Type} [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {o : S} {c : E → ℕ} {N : ℕ}
  {q : E → ℕ} {t b d ε : ℝ} {P : M.Plant o I}

theorem run_constant {X : Type} [Fintype X] (L : M.UnitLaw X) {f : ℕ → ℝ}
    (σ : ℕ → X → A) (q : E → ℕ) (n : ℕ) (i : X) (h : f 0 = 1) :
    L.run 0 σ n i f = L.run q σ n i 1 := by
  induction n generalizing f i with
  | zero => exact h
  | succ n ih =>
    rw [run,run]
    refine sum_congr rfl fun e _ => ?_
    split
    · exact sum_congr rfl fun j _ => congrArg (_ * ·) (ih _ (by simpa using h))
    rfl

theorem unmarked {X : Type} [Fintype X] (L : M.UnitLaw X) (he : 0 ≤ ε)
    (strategy : ℕ → ℕ → X → A) (q : E → ℕ) (n : ℕ) (i : X) :
    L.chance 0 ε i strategy n = L.run q (strategy n) n i 1 :=
  run_constant L _ _ _ _ (if_pos (by simpa using mul_nonneg he (Nat.cast_nonneg (α:=ℝ) n)))

variable [Fintype S] [Fintype A]

theorem sparse_price (hp : M.paid) (h : M.zeroCost o q < b) :
    ∃ t : ℝ, t ≤ 0 ∧ M.best o q t < b := by
  have hb := (M.zeroCost_nn o q).trans_lt h
  let T := M.admitted o ∩ {x | b ≤ exp (M.value x)}
  have hk : IsCompact T :=
    (M.admitted_compact o).inter_right (isClosed_le continuous_const M.rows.entropy_continuous.rexp)
  have he : ∃ t : ℝ, t ≤ 0 ∧ ∀ x ∈ T, t * quota q x < log b := by
    rcases T.eq_empty_or_nonempty with ht|ht
    · exact ⟨0,le_rfl,by simp [ht]⟩
    obtain ⟨x,hx,hu⟩ := hk.exists_isMinOn ht (show Continuous (quota q) by unfold quota; fun_prop).continuousOn
    have hh : 0 < quota q x := by
      refine (quota_nn hx.1 q).lt_of_ne ?_
      intro hz
      exact h.not_ge ((show b ≤ exp (M.value x) from hx.2).trans
        ((M.zeroCost_is o q).2 (Or.inr ⟨x,⟨hx.1,hz.symm⟩,rfl⟩)))
    let t := min 0 ((log b-1)/quota q x)
    refine ⟨t,min_le_left ..,fun y hy => ?_⟩
    exact (mul_le_mul_of_nonpos_left (hu hy) (min_le_left ..)).trans_lt
      (((le_div_iff₀ hh).mp (min_le_right ..)).trans_lt (sub_lt_self _ one_pos))
  obtain ⟨t,ht,hu⟩ := he
  refine ⟨t,ht,?_⟩
  rcases (M.best_is o q t).1 with hz|⟨x,hx,he⟩
  · exact hz.trans_lt hb
  rw [←he,scoreAt]
  by_cases hh : b ≤ exp (M.value x)
  · obtain ⟨D,hD,hf⟩ := hx
    apply (lt_log_iff_exp_lt hb).mp
    exact (add_le_of_nonpos_left (M.nonpositive hp hf)).trans_lt (hu x ⟨⟨D,hD,hf⟩,hh⟩)
  exact (exp_le_exp.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg ht (quota_nn hx q)))).trans_lt (lt_of_not_ge hh)

theorem sparse_gap (hp : M.paid) (h : M.zeroCost o q < b) :
    ∃ t d : ℝ, t ≤ 0 ∧ M.best o q t < d ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, exp (-(ε*t))*d < b := by
  obtain ⟨t,ht,hh⟩ := sparse_price hp h
  obtain ⟨d,h1,h2⟩ := exists_between hh
  have hu : Continuous (fun ε : ℝ => exp (-(ε*t))*d) := by fun_prop
  exact ⟨t,d,ht,h1,hu.continuousWithinAt.eventually (gt_mem_nhds (by simpa using h2))⟩

variable [Fintype J]

theorem rare_formula (hp : M.paid) (hs : P.supports) (q : E → ℕ) :
    Tendsto (P.scale q) (𝓝[>] 0) (𝓝 (M.zeroCost o q)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact hb.trans_le (Plant.attainable hs he)
  intro b hb
  obtain ⟨t,d,ht,hd,hh⟩ := sparse_gap hp hb
  filter_upwards [hh] with ε he
  exact (P.scale_bound q ε ht).trans_lt ((mul_lt_mul_of_pos_left hd (exp_pos _)).trans he)

theorem forced (hp : M.paid) (h : M.zeroCost o q < b) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ r < b ∧
      ∀ (X : Type) [Fintype X] (L : M.UnitLaw X) (i : X), L.mode i = o →
        ∃ C : ℝ, 0 < C ∧ ∀ strategy n, L.chance q ε i strategy n ≤ C*r^n := by
  obtain ⟨t,d,ht,hd,hh⟩ := sparse_gap hp h
  obtain ⟨ε,he,hu⟩ := (hh.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)).exists
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  refine ⟨ε,_,hu,mul_pos (exp_pos _) ((M.best_nn ..).trans_lt hd),he,fun X _ L i hi => ?_⟩
  apply exponential ((M.best_nn ..).trans_lt ha) ht _ ha'
  intro D hD x hx
  rw [hi] at hD
  exact ((M.best_is o q t).2 (Or.inr ⟨x,⟨D,hD,hx⟩,rfl⟩)).trans_lt ha

end RenewableSelfRevision.Supply.Menu
