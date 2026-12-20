import RenewableSelfRevision.Missed.Criterion

/-! Even if a costly alternate route can refill the entire store,
the unmarked critical order and the surplus logarithmic slope persist. -/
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
open Routed
variable {W D}

theorem Available.inherit (h : Available D W p) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ 0, ∀ b r : ℝ, 1 ≤ b → 0 < r → r ≤ 1 →
      (∀ n i, (Q).probability n i (Routed.paid R o B i) ≤ b*exp (-r*(n:ℝ))) →
      ∀ n : ℕ, W B n / λ₀^n ≤ C * exp (-(rent p b*r)*n) := by
  obtain ⟨C,hC,hc⟩ := h.convert
  refine ⟨C*exp 1,by positivity,?_⟩
  intro B hB b r hb hr hr' hu n
  rw [mul_assoc]
  refine hc B hB n _ (by positivity) ?_
  exact transfer (D.test hB h.nn h.strict) h.nn h.strict.le hb hr hr'
    (fun n i x => (D.carried_test hB i x n).trans (hu _ _)) n

theorem Available.critical (h : Available D W p) (hp : Passing M R o) (hf : Critical M R o) :
    ∃ a b C H : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ 0 < H ∧ ∀ᶠ B in atTop,
      (∀ n : ℕ, C*exp (-(a/B^2)*n) ≤ W B n / λ₀^n ∧
        W B n / λ₀^n ≤ H*exp (-(b/B^2)*n)) ∧
      0 < factor (W B) ∧ b ≤ B^2 * log (λ₀ / factor (W B)) ∧
        B^2 * log (λ₀ / factor (W B)) ≤ a := by
  let k := chi M R o
  have hk : 0 < k := chi_positive M R o hf
  obtain ⟨C,hC,hl⟩ := physical_critical M R o hp.1 (lower_reference M R o hp)
    (upper_reference M R o hf) hk
  obtain ⟨b,hb,hu⟩ := Service.uniform_upper Q (R.start o) (vector R o)
    (ContinuousLinearMap.pi (Routed.projection R o)) (Routed.paid R o)
    (vector_center R o) (paid_upper R o) (r:=-(k/2))
    (by linarith) (show -k < -(k/2) by linarith)
  obtain ⟨H,hH,hD⟩ := h.inherit
  have hc : 0 < C := one_pos.trans_le hC
  have hr := rent_pos h.strict hb
  refine ⟨k+k,rent p b*(k/2),C⁻¹,H,by positivity,by positivity,by positivity,hH,?_⟩
  filter_upwards [hl,hu,eventually_gt_atTop (0:ℝ),eventually_ge_atTop k,eventually_ge_atTop (1:ℝ)] with B hlo hup hB hB' hB1
  have hv : k/2/B^2 ≤ 1 := (div_le_one (by positivity : 0 < B^2)).mpr (by nlinarith)
  have he (n : ℕ) := hD B hB.le b (k/2/B^2) hb (by positivity) hv
    (fun n i => by rw [← neg_div,mul_comm (-(k/2)/_)]; exact hup n i) n
  have hboth (n : ℕ) : C⁻¹*exp (-((k+k)/B^2)*n) ≤ W B n / λ₀^n ∧
      W B n / λ₀^n ≤ H*exp (-((rent p b*(k/2))/B^2)*n) := by
    refine ⟨(hlo n).1.trans (div_le_div_of_nonneg_right (h.offered _ hB.le n)
      (pow_nonneg M.eigen.pos.le _)),?_⟩
    rw [mul_div_assoc]
    exact he n
  obtain ⟨h0,h1,h2⟩ := loss_bounds M.eigen.pos (inv_pos.mpr hc) hH hboth
  exact ⟨hboth,h0,(div_le_iff₀' (by positivity : 0 < B^2)).mp h1,
    (le_div_iff₀' (by positivity : 0 < B^2)).mp h2⟩

theorem Available.surplus (h : Available D W p) (hp : Passing M R o) (hf : ¬ Critical M R o)
    {α : ℝ} (hα : Perron.leastRoot Q (R.lists o) α) {δ : ℝ} (hd : 0 < δ) (ha : δ < α) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ᶠ B in atTop,
      (∀ n : ℕ, C*exp (-exp (-(α-δ)*B)*n) ≤ W B n / λ₀^n ∧
        W B n / λ₀^n ≤ H*exp (-exp (-(α+δ)*B)*n)) ∧
      0 < factor (W B) ∧ exp (-(α+δ)*B) ≤ log (λ₀ / factor (W B)) ∧
        log (λ₀ / factor (W B)) ≤ exp (-(α-δ)*B) := by
  obtain ⟨H,hH,hD⟩ := h.inherit
  have he : 1 ≤ exp 1 := one_le_exp_iff.mpr zero_le_one
  have hr := rent_pos h.strict he
  have hc := zero_lt_one.trans_le M.distortion_ge
  have hl := physical_surplus M R o hp hf hα hd ha
  have hu := Perron.uniform_surplus Q (R.lists o) (R.start o) (half_pos hd)
    (by linarith : δ/2 < α) (surplus_of_noncritical M R o hp hf) hα
  have hv := (Perron.exp_decay (half_pos hd) 0).eventually_lt_const hr
  let C := (M.distortion * exp 1)⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hl,hu,hv,eventually_gt_atTop (0:ℝ)] with B hlo hup hb hB
  have ht : exp (-(α+δ/2)*B) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hB.le)
  have hr' : exp (-(α+δ)*B) ≤ rent p (exp 1)*exp (-(α+δ/2)*B) := by
    rw [show -(α+δ)*B = (-(δ/2)*B+0)+ -(α+δ/2)*B by ring,exp_add]
    exact mul_le_mul_of_nonneg_right hb.le (exp_pos _).le
  have hboth (n : ℕ) : C*exp (-exp (-(α-δ)*B)*n) ≤ W B n / λ₀^n ∧
      W B n / λ₀^n ≤ H*exp (-exp (-(α+δ)*B)*n) := by
    refine ⟨(hlo n).1.trans (div_le_div_of_nonneg_right (h.offered _ hB.le n)
      (pow_nonneg M.eigen.pos.le _)),?_⟩
    refine (hD B hB.le _ _ he (exp_pos _) ht (fun n i => (hup n i).2) n).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr') (Nat.cast_nonneg _))) hH.le
  exact ⟨hboth,loss_bounds M.eigen.pos hC hH hboth⟩

theorem Available.slope (h : Available D W p) (hp : Passing M R o) (hf : ¬ Critical M R o)
    {α : ℝ} (ha : 0 < α) (hα : Perron.leastRoot Q (R.lists o) α) :
    Tendsto (fun B => log (log (λ₀ / factor (W B))) / B) atTop (𝓝 (-α)) := by
  apply log_limit ha
  intro δ hd hδ
  obtain ⟨_,_,_,_,hh⟩ := h.surplus hp hf hα hd hδ
  exact hh.mono fun _ hB => hB.2.2

end RenewableSelfRevision.Missed
