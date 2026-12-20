import RenewableSelfRevision.Contract.Criterion

/-! A fixed fractional loss and diverging physical stock floors. -/
noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

variable (Q : Law S A) (Y : S → A → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hu : ℓ < 1)

theorem clip_dist (x y : ℝ) : |max 0 x - max 0 y| ≤ |x-y| := by
  rw [abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [max_eq_left,max_eq_right,hx,hy] <;> constructor <;>
      linarith [le_abs_self (x-y),neg_le_abs (x-y)]

def leak (hℓ : 0 < ℓ) (hu : ℓ < 1) : Model Q Unit where
  update i a x _ := max 0 ((1-ℓ)*x () - Y i a)
  guard i a := {x | Y i a ≤ (1-ℓ)*x ()}
  k := 1-ℓ
  nn := sub_nonneg.mpr hu.le
  strict := sub_lt_self _ hℓ
  positive _ _ _ _ _ _ := le_max_left ..
  mono _ _ _ _ _ _ h _ :=
    max_le_max le_rfl (sub_le_sub
      (mul_le_mul_of_nonneg_left (h ()) (sub_nonneg.mpr hu.le)) le_rfl)
  contract i a _ x y _ _ := by
    rw [dist_eq_norm,dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (norm_nonneg _))).mpr
      (fun _ => ?_)
    rw [Pi.sub_apply,Real.norm_eq_abs]
    refine (clip_dist _ _).trans ?_
    rw [sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hu)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) ()) (sub_nonneg.mpr hu.le)
  closed i a _ := isClosed_le continuous_const (continuous_const.mul (continuous_apply ()))
  upper _ _ _ _ _ _ h hh := hh.trans (mul_le_mul_of_nonneg_left (h ()) (sub_nonneg.mpr hu.le))

variable [Fintype S]

theorem leak_deficit (h : (leak Q Y hℓ hu).passes) {i : S} {x : Unit → ℝ}
    (hx : x ∈ (leak Q Y hℓ hu).attractor i) {w : List A} (hw : Q.admissible i w) :
    (leak Q Y hℓ hu).run i x w ∈ (leak Q Y hℓ hu).attractor (Q.last i w) ∧
    (leak Q Y hℓ hu).run i x w () + Q.accumulated Y i w ≤ x () := by
  induction w generalizing i x with
  | nil => exact ⟨hx,(add_zero _).le⟩
  | cons a w ih =>
    let M := leak Q Y hℓ hu
    have hg : Y i a ≤ (1-ℓ)*x () := h i a hw.1 hx
    have hn : 0 ≤ x () := (M.attractor_bounds hx).1 ()
    have he : M.update i a x () = (1-ℓ)*x () - Y i a := max_eq_right (sub_nonneg.mpr hg)
    obtain ⟨hd,hb⟩ := ih (M.attractor_next hw.1 hx) hw.2
    refine ⟨hd,?_⟩
    rw [Model.run,accumulated]
    rw [he] at hb
    linarith [mul_nonneg hℓ.le hn]

theorem leak_obstruction (hc : Perron.positiveCircuit Q Y) : ¬ (leak Q Y hℓ hu).passes := by
  intro hh
  obtain ⟨i,w,hw,hi,hpos⟩ := hc
  let M := leak Q Y hℓ hu
  obtain ⟨x,hx,hmin⟩ := (M.attractor_compact i).exists_isMinOn
    (M.attractor_nonempty i) (continuous_apply ()).continuousOn
  obtain ⟨hy,hb⟩ := leak_deficit Q Y hℓ hu hh hx hw
  rw [hi] at hy
  have he : x () ≤ (leak Q Y hℓ hu).run i x w () := hmin hy
  linarith

theorem leak_uniform_gap [Nonempty S] (hc : Perron.positiveCircuit Q Y) :
    ∃ r : ℝ, r < 1 ∧ ∀ B : ℝ, 0 ≤ B → ∀ i, Perron.Block.factor (fun n =>
      Q.probability n i ((leak Q Y hℓ hu).accepted B i (Model.full B))) ≤ r :=
  (leak Q Y hℓ hu).normalized_gap (leak_obstruction Q Y hℓ hu hc)

theorem macroscopic_floor (M : Model Q I) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ i w, List.length w = n →
      M.accepted B i (Model.full B) w → ‖M.actual B i (Model.full B) w‖ < d*B := by
  filter_upwards [eventually_gt_atTop ((M.radius+1)/d),eventually_ge_atTop (0:ℝ)] with B hh hB
  have he := (div_lt_iff₀' hd).mp hh
  filter_upwards [(M.scales ‖(Model.full B : I → ℝ)‖).eventually_lt_const zero_lt_one]
    with n hn i w hw ha
  have hg := M.legal ha
  obtain ⟨hl,hu'⟩ := M.actual_bounds hB hg (Model.full_nn hB) le_rfl
  refine ((Model.norm_mono hl hu').trans (M.run_bound hg (Model.full_nn hB))).trans_lt ?_
  rw [hw,add_comm]
  exact (add_lt_add_left hn _).trans he

end RenewableSelfRevision.Contract

