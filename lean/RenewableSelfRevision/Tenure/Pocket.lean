import RenewableSelfRevision.Ensemble.Order

noncomputable section
namespace RenewableSelfRevision.Tenure.Pocket
open Filter Topology Real Finset Ensemble
variable {p : ℕ → ℝ} {a κ : ℝ}

/-- n=0 in p means one pocket is already present. -/
def mass (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-p n)*∏ j ∈ Finset.range n, p j

theorem geometric (ha : 0 < a) :
    (∀ n, mass p (n+1) = (1-a)*a^n) ↔ ∀ n, p n = a := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he := h n
      rw [mass,prod_congr (s₂:=Finset.range n) rfl
        (fun i hi => ih i (mem_range.mp hi)),prod_const,card_range] at he
      linarith [mul_right_cancel₀ (pow_pos ha n).ne' he]
  intro h n
  simp [mass,h]

theorem price (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Size.Formation (mass fun _ => a) (-log a) 1 := by
  have he : mass (fun _ => a) = paidLayers ((1-a)/a) a id := by
    funext n
    cases n with
    | zero => simp [mass,paidLayers]
    | succ n =>
      simp [mass,paidLayers,pow_succ]
      have hp := ha.1
      field_simp
  rw [he]
  exact serial_price (div_pos (sub_pos.mpr ha.2) ha.1) ha

theorem polynomial (ha : a ∈ Set.Ioo (0:ℝ) 1) (k : ℕ) :
    Summable fun n : ℕ => (n:ℝ)^k * mass (fun _ => a) n := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one k
    (r:=a) (by rw [Real.norm_eq_abs,abs_of_pos ha.1]; exact ha.2)
  apply Summable.of_norm_bounded_eventually
    ((ht.mul_right ((1-a)/a)).norm)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with n hn
  cases n
  · omega
  simp only [mass,prod_const,card_range,pow_succ a]
  apply le_of_eq
  congr 1
  have hp := ha.1
  field_simp

theorem marginal : (0.5:ℝ)*0.75+0.5*(1-0.75) = 0.5 ∧
    ∀ n, mass (fun _ => 0.75) (n+1) = 0.25*0.75^n := by
  norm_num [mass,div_pow]

theorem general (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (hk : 0 < κ)
    (ht : Tendsto (fun n : ℕ =>
      (-(∑ j ∈ Finset.range n, log (p j))-log (1-p n))/((n:ℝ)+1)) atTop (𝓝 κ)) :
    Size.Formation (mass p) κ 1 := by
  have hh (n : ℕ) : 0 < mass p (n+1) :=
    mul_pos (sub_pos.mpr (hp n).2) (prod_pos fun i _ => (hp i).1)
  refine ⟨one_pos,hk,?_,rfl,?_,?_⟩
  · rintro (_|n)
    · exact le_rfl
    exact (hh n).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    cases n; omega
    exact hh _
  rw [←tendsto_add_atTop_iff_nat 1]
  apply ht.congr
  intro n
  rw [mass,log_mul (sub_pos.mpr (hp n).2).ne' (prod_pos fun i _ => (hp i).1).ne',
    log_prod _ _ (fun j _ => (hp j).1.ne'),rpow_one,Nat.cast_add,Nat.cast_one]
  ring

end RenewableSelfRevision.Tenure.Pocket
