import RenewableSelfRevision.HistoricalDynamics.Exhaustion
import RenewableSelfRevision.HistoricalDynamics.Entrance

noncomputable section
namespace RenewableSelfRevision.Individual

/-- 54.51. The passive species, fuel and combinatorial scale factors may
all enter the state-dependent prefactor. The reactant requirement only
applies to a transition that increases an active coordinate. -/
theorem inactive {X J I : Type*} [Fintype I] (stock : X → I → ℕ)
    (needs : J → I → ℕ) (rate : X → J → ℝ) (post : X → J → X)
    (guard : ∀ x j i, stock x i < stock (post x j) i → ∃ k, 0 < needs j k)
    {x y : X} (hx : ∀ i, stock x i = 0)
    (h : Relation.ReflTransGen (fun u v => ∃ j, v = post u j ∧
        0 < rate u j * ∏ i, ((stock u i).choose (needs j i) : ℝ)) x y) :
    ∀ i, stock y i = 0 := by
  classical
  refine HistoricalDynamics.cut _ {u | ∀ i, stock u i = 0} ?_ x hx y h
  rintro u hu v ⟨j,rfl,hj⟩ i
  by_contra hn
  have hp := Nat.pos_of_ne_zero hn
  obtain ⟨k,hk⟩ := guard u j i (by rw [hu i];exact hp)
  have he : ∏ l, ((stock u l).choose (needs j l) : ℝ) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [hu k,Nat.choose_eq_zero_of_lt hk,Nat.cast_zero]
  rw [he,mul_zero] at hj
  exact lt_irrefl _ hj

/-- K2. A prefix probability can include the desired word and other
qualifying routes. Its lower estimate uses the FULL rate in each ratio. -/
theorem total_rate {n E : ℕ} {a b p : ℕ → ℝ} {l L : ℝ} (hl : 0 < l)
    (start : p 0 = 1)
    (step : ∀ i < n+E+1, l ≤ a i ∧ 0 ≤ b i ∧ a i+b i ≤ L ∧
      p i * (a i / (a i+b i)) ≤ p (i+1)) :
    0 < (l/L)^(n+E+1) ∧ (l/L)^(n+E+1) ≤ p (n+E+1) := by
  obtain ⟨ha,hb,hc,_⟩ := step 0 (by omega)
  have hL : 0 < L := by linarith
  refine ⟨by positivity,?_⟩
  suffices ∀ k ≤ n+E+1, (l/L)^k ≤ p k from this _ le_rfl
  intro k hk
  induction k with
  | zero => simp [start]
  | succ k ih =>
    obtain ⟨hx,hy,hz,hp⟩ := step k (by omega)
    have hpos := hl.trans_le hx
    have hrate : l/L ≤ a k / (a k+b k) :=
      by
        rw [div_le_div_iff₀ hL (by positivity)]
        exact mul_le_mul hx hz (by positivity) hpos.le
    rw [pow_succ]
    exact (mul_le_mul (ih (by omega)) hrate (by positivity)
      (le_trans (by positivity) (ih (by omega)))).trans hp

theorem rivals_only {n E : ℕ} {a b p : ℕ → ℝ} {l L : ℝ} (hl : 0 < l)
    (start : p 0 = 1)
    (step : ∀ i < n+E+1, l ≤ a i ∧ 0 ≤ b i ∧ b i ≤ L ∧
      p i * (a i / (a i+b i)) ≤ p (i+1)) :
    0 < (l/(l+L))^(n+E+1) ∧ (l/(l+L))^(n+E+1) ≤ p (n+E+1) := by
  refine total_rate (a:=fun _ => l) (b:=fun _ => L) hl start ?_
  intro i hi
  obtain ⟨ha,hb,hc,hp⟩ := step i hi
  have hL := hb.trans hc
  refine ⟨le_rfl,hL,le_rfl,?_⟩
  have hpos := hl.trans_le ha
  have hr : l/(l+L) ≤ a i / (a i + b i) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul ha hc hb hpos.le]
  have nn (k : ℕ) (hk : k ≤ i) : 0 ≤ p k := by
    induction k with
    | zero => rw [start];norm_num
    | succ k ih =>
      obtain ⟨hx,hy,_,hw⟩ := step k (by omega)
      have := hl.trans_le hx
      exact le_trans (mul_nonneg (ih (by omega)) (by positivity)) hw
  exact (mul_le_mul_of_nonneg_left hr (nn i le_rfl)).trans hp

end RenewableSelfRevision.Individual
