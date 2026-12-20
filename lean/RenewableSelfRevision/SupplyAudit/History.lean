import RenewableSelfRevision.SupplyAudit.Choices

noncomputable section
namespace RenewableSelfRevision.Supply.Menu.UnitLaw
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X Y : Type} [Fintype X] [Fintype E] [Fintype A] {M : Menu S E A J}
  {L : M.UnitLaw X} {q : E → ℕ} {t b d ε : ℝ} {i : X} {f : ℕ → ℝ}

theorem paths_nn (u : Policy A X E Y) (y : Y) (hf : 0 ≤ f) (n : ℕ) :
    0 ≤ L.paths q u n i y f := by
  induction n generalizing f y i with
  | zero => exact hf 0
  | succ n ih =>
    rw [paths]
    refine sum_nonneg fun a _ => mul_nonneg (u.nn n y i a) (sum_nonneg fun e _ => ?_)
    split
    · exact sum_nonneg fun j _ => mul_nonneg (L.nn i e j) (ih _ (fun k => hf (q e + k)))
    exact le_rfl

variable [Fintype S] [Fintype J]

/-- Memory may encode the entire paid history. A different lottery
and starting record may be used for each horizon. -/
theorem history_factor (u : ℕ → Policy A X E Y) (y : ℕ → Y)
    (hb : 0 ≤ b) (ht : t ≤ 0)
    (hc : ∀ D, M.Sector (L.mode i) D → ∀ x ∈ M.flows D, exp (M.value x+t*quota q x) ≤ b)
    (ε : ℝ) :
    Perron.Block.factor (fun n => L.paths q (u n) n i (y n) (few ε n)) ≤ exp (-(ε*t))*b := by
  by_contra! h
  obtain ⟨d,h₁,h₂⟩ := exists_between ((lt_div_iff₀' (exp_pos _)).mpr h)
  obtain ⟨a,ha,ha'⟩ := exists_between h₁
  obtain ⟨v,hv,hu⟩ := common_price (L:=L) (i:=i) (hb.trans_lt ha)
    (fun D hD x hx => (hc D hD x hx).trans_lt ha) ha'
  obtain ⟨c,hc',hv'⟩ := finite_ratio (fun _ => 1) hv
  have hd := hb.trans h₁.le
  let z := fun j => c*v j
  have hz (j) (hj : reach L.graph i j) (r : A) : L.row q t j r z ≤ d * z j := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hu j hj r) hc'.le).trans_eq
      (mul_left_comm ..))
    rw [row,row,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split
    · rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm ..
    rw [mul_zero]
  apply ((lt_div_iff₀' (exp_pos _)).mp h₂).not_ge
  refine Perron.Block.factor_le (mul_pos hc' (hv i))
    (mul_nonneg (exp_pos _).le hd) (fun n => paths_nn _ _ ?_ n) (fun n => ?_)
  · intro k
    simp [few]
    split <;> simp
  · have hh := path_bound (f:=few ε n) hd (v:=z) hv' hz (exp_pos _).le (fun _ => low_tail ht)
      .refl (u n) (y n) n
    rw [mul_pow,←exp_nat_mul,mul_comm (n:ℝ),mul_comm (c*v i)]
    exact hh
end RenewableSelfRevision.Supply.Menu.UnitLaw
