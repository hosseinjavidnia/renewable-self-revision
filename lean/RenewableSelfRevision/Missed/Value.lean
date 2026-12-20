import RenewableSelfRevision.Missed.Path

/-! Any common bound on the physical experiments applies to a
supremum without assuming the existence of an optimal controller. -/
noncomputable section
namespace RenewableSelfRevision.Missed
open Filter Finset Topology Markov Markov.Law Real Soft Transport Perron.Block Reserve
open scoped Classical
variable {S A X V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Perron.Block S A) (R : Routes M.eigen.law V) (o : S)
    {p B K c d : ℝ} {n : ℕ}

local notation "Q" => R.lifted o
local notation "Z" => R.Lift o
local notation "T" => M.eigen.law
local notation "λ₀" => M.eigen.root

variable {M R o} (D : Menu M R o X) (W : ℝ → ℕ → ℝ)

def height (i : Z) := log (M.eigen.v (R.mode o i))

def Experiment (p : ℝ) (B : ℝ) (n : ℕ) (u : ℝ) :=
  ∃ x, physical Q (D.actions B) (log λ₀) (height (R:=R) (o:=o)) 0 p (fun _ => True)
    n (R.start o) x 0 u

structure Available (p : ℝ) : Prop where
  nn : 0 ≤ p
  strict : p < 1
  offered : ∀ B ≥ 0, ∀ n, survival M R o B n ≤ W B n
  envelope : ∀ B ≥ 0, ∀ n b, (∀ u, Experiment D p B n u → u ≤ b) → W B n ≤ b

variable {W D}

theorem Available.nonneg (h : Available D W p) (hB : 0 ≤ B) (n : ℕ) : 0 ≤ W B n :=
  (M.mass_nn _ _ _).trans (h.offered B hB n)

theorem Available.convert (h : Available D W p) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ 0, ∀ (n : ℕ) (a : ℝ), 0 ≤ a →
      dominates Q (D.rule B) p 0 n a → W B n / λ₀^n ≤ C*a := by
  obtain ⟨H,_,hH⟩ := finite_bound (height (M:=M) (R:=R) (o:=o))
  refine ⟨exp (2*H),exp_pos _,?_⟩
  intro B hB n a ha ht
  rw [div_le_iff₀ (pow_pos M.eigen.pos n)]
  apply h.envelope _ hB n _
  rintro v ⟨x,hv⟩
  have hh (i : Z) (z : ℝ) (_ : True) :
      0 ≤ height (M:=M) (R:=R) (o:=o) i + H + (0 : ℝ →L[ℝ] ℝ) z + 0*(0 : ℝ →L[ℝ] ℝ) z := by
    simp only [ContinuousLinearMap.zero_apply,mul_zero,add_zero]
    linarith [(abs_le.mp (hH i)).1]
  have hw := reprice Q (D.actions B) (log λ₀) (height (R:=R) (o:=o)) 0 p _ 0 0 H hh hv
  have hv' := (div_le_iff₀ (exp_pos _)).mp (ht _ _ _ hw)
  refine hv'.trans ?_
  simp only [map_zero,mul_zero,add_zero]
  rw [mul_comm _ a,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  have he : λ₀^n = exp (n*log λ₀) := by rw [Real.exp_nat_mul,Real.exp_log M.eigen.pos]
  rw [he,← exp_add,exp_le_exp]
  linarith [(abs_le.mp (hH (R.start o))).2]

theorem scale {z d C : ℝ} (hz : 0 < z) (hc : 0 < C) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hu : ∀ n : ℕ, v n / z^n ≤ C * exp (-d*n)) :
    factor v ≤ z * exp (-d) := by
  apply factor_le hc (by positivity) hv
  intro n
  have hh := (div_le_iff₀ (pow_pos hz n)).mp (hu n)
  rwa [mul_comm (-d),exp_nat_mul,mul_assoc,mul_comm _ (z^n),← mul_pow] at hh

theorem Available.upper (h : Available D W p) (hB : 0 ≤ B) : factor (W B) ≤ λ₀ := by
  obtain ⟨C,hC,hh⟩ := h.convert
  have hu := scale (d:=0) M.eigen.pos hC (h.nonneg hB) (fun n => by
    rw [neg_zero,zero_mul,exp_zero]
    exact hh B hB n 1 zero_le_one (one (D.test hB h.nn h.strict) _))
  rwa [neg_zero,exp_zero,mul_one] at hu

theorem Available.lower (h : Available D W p) (hB : 0 ≤ B) :
    factor (survival M R o B) ≤ factor (W B) := by
  obtain ⟨C,hC,hh⟩ := h.convert
  have he (n : ℕ) : W B n ≤ C * λ₀^n := by
    have hu := hh B hB n 1 zero_le_one (one (D.test hB h.nn h.strict) _)
    rwa [mul_one,div_le_iff₀ (pow_pos M.eigen.pos n)] at hu
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => W B n ^ (1 / (n:ℝ))) :=
    (root_geometric hC M.eigen.pos.le).isBoundedUnder_le.mono_le
      (Eventually.of_forall fun n => Real.rpow_le_rpow (h.nonneg hB n) (he n) (by positivity))
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    Real.rpow_le_rpow (M.mass_nn _ _ _) (h.offered B hB n) (by positivity))
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ =>
      Real.rpow_nonneg (M.mass_nn _ _ _) _)) hb

end RenewableSelfRevision.Missed
