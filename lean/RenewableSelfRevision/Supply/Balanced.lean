import RenewableSelfRevision.Supply.Tables

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler
open scoped Classical Nat
variable {S E A J : Type} [Fintype E] {D : Set E} {x y : E → ℝ} {M : Menu S E A J}
  {a : S → A} {r : S} {c : E → ℕ} {N : ℕ}

def cycleMass (M : Menu S E A J) (r : S) (σ : ℕ → S → A) (N : ℕ) (c : E → ℕ) :=
  mass M.toGraph r (fun j => M.select (σ j)) N r c

theorem live_counts (T : Tree M.toGraph D r) (hx : x ∈ M.flows D)
    (hy : ∀ e ∈ D, 0 < x e) (hc : integralCounts x N c) : safe T c := by
  constructor
  · intro e he
    by_contra hn
    exact ((counts_pos hc _).mp he).ne' (hx.1.2 e hn)
  exact fun e he _ => (counts_pos hc _).mpr (hy _ (T.step _ he).1)

omit [Fintype E] in
theorem counts_many (hc : integralCounts x N c) (k : ℕ) :
    ∃ n ≥ k, ∃ d, integralCounts x n d := by
  have hn := hc.1
  refine ⟨(k+1)*N,(Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hn),
    fun e => (k+1)*c e,by positivity,?_⟩
  intro e
  simp only [Nat.cast_mul,hc.2,mul_assoc]

variable [Fintype S] [Fintype A]

theorem tables (T : Tree M.toGraph D r) (hx : x ∈ M.flows D)
    (hy : ∀ e ∈ D, 0 < x e) (hc : integralCounts x N c) (a : S → A) :
    ∃ σ : ℕ → S → A, (∀ j i, ¬outgoing M.toGraph D i → σ j i = a i) ∧
      exp (N*M.value x - (Fintype.card S + (Fintype.card E:ℝ))*err N) ≤
        M.cycleMass r σ N c := by
  let p := M.mixture x a
  obtain ⟨σ,hs,hh⟩ := extract (G:=M.toGraph) (r:=r) (i:=r) (N:=N) (c:=c)
    (p:=fun _ => p) (M.table_total x a) (table_nn hx.1.1) M.select N
      (fun _ _ => M.table_mix x a)
  refine ⟨σ,fun j => defaults hx (hs j),le_trans ?_ (hh.trans_eq ?_)⟩
  · have hp : 0 ≤ p := fun e => mul_nonneg (mix_nn hx.1.1 _ _) (M.pos e).le
    have hu := tour hp (live_counts T hx hy hc)
      (counts_balance ((M.flows_iff.mp hx).1) hc) (counts_total hx.1.1 hc)
    have hk : 0 < estimate M.toGraph r p c := by
      refine div_pos (mul_pos (prod_pos fun _ _ => by positivity) (prod_pos fun e _ => ?_))
        (prod_pos fun _ _ => by positivity)
      by_cases he : 0 < c e
      · exact pow_pos (mix_pos hx.1.1 _ ((counts_pos hc _).mp he)) _
      simp [Nat.eq_zero_of_not_pos he]
    refine le_trans ((le_log_iff_exp_le hk).mp ?_) hu
    rw [←mix_entropy hx a]
    exact lower_estimate hx.1.1 hc (mix_pos hx.1.1)
  apply mass_local
  intro j hj e _
  rw [if_pos hj]

variable [Fintype J]
theorem block (h : ∀ i, outgoing M.toGraph D i → goes M.toGraph D i r)
    (hx : x ∈ M.flows D) (hy : y ∈ M.flows D) (hp : ∀ e ∈ D, 0 < y e)
    (a : S → A) {b : ℝ} (hb : b < M.value x) {U : Set (E → ℝ)} (hU : IsOpen U) (hu : x ∈ U)
    (k : ℕ) :
    ∃ (z : E → ℝ) (N : ℕ) (c : E → ℕ) (σ : ℕ → S → A),
      k ≤ N ∧ z ∈ U ∧ z ∈ M.flows D ∧ integralCounts z N c ∧
      (∀ j i, ¬outgoing M.toGraph D i → σ j i = a i) ∧
      exp (N*b) ≤ M.cycleMass r σ N c := by
  obtain ⟨T⟩ := tree h
  obtain ⟨z,⟨hz,hb'⟩,hf,ht,N,c,hc⟩ := integer_approx (g:=M.feature)
    (hU.inter (isOpen_lt continuous_const M.rows.entropy_continuous)) ⟨hu,hb⟩ hx hy hp
  let C := (Fintype.card S:ℝ) + Fintype.card E
  have hh : Tendsto (fun n : ℕ => C * err n / n) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using loss.const_mul C
  have hg := hh.eventually_lt_const (sub_pos.mpr hb')
  obtain ⟨m,hm⟩ := eventually_atTop.1 hg
  obtain ⟨n,hn,d,hd⟩ := counts_many hc (max k m)
  obtain ⟨σ,hs,he⟩ := tables T hf ht hd a
  refine ⟨z,n,d,σ,(le_max_left ..).trans hn,hz,hf,hd,hs,le_trans (exp_le_exp.mpr ?_) he⟩
  have hq : C * err n < (M.value z - b)*n :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hd.1)).mp (hm n ((le_max_right ..).trans hn))
  unfold C at hq
  linarith

end RenewableSelfRevision.Supply.Menu
