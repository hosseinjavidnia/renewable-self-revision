import RenewableSelfRevision.Predictor.Switch
import RenewableSelfRevision.Predictor.Filter

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

variable {X Y : Type*} [TopologicalSpace X] {o : X}

theorem continuous_terminal {ν : X → S → ℝ} {K Q : X → Matrix S S ℝ}
    (hn : Continuous ν) (hk : Continuous K) (hq : Continuous Q)
    (h : 0 < alive (ν o) (K o)) (t : ℝ) :
    ContinuousAt (fun x => alive (posterior (ν x) (K x)) (flow (Q x) t)) o := by
  let f := fun z : (S → ℝ) × Matrix S S ℝ => alive z.1 z.2
  have hc : Continuous f := continuous_alive continuous_fst continuous_snd
  let g := fun x => (posterior (ν x) (K x),flow (Q x) t)
  have hg : ContinuousAt g o := (continuous_posterior hn hk h).prodMk
    (((continuous_flow t).comp hq).continuousAt)
  change ContinuousAt (f ∘ g) o
  exact hc.continuousAt.comp hg

theorem flow_product {Q K : X → Matrix S S ℝ} (t : ℝ)
    (hk : Continuous K) (hq : Continuous Q) :
    Continuous (fun x => K x * flow (Q x) t) := hk.mul ((continuous_flow t).comp hq)

def chooseAt (w u v : Y → ℝ) (y : Y) := 0 < w y ∧ u y < v y

def picked (c : Y → Prop) (u v : Y → ℝ) (y : Y) := if c y then v y else u y

theorem terminal_point (w u v : Y → ℝ) (c : Y → Prop)
    (hw : ∀ y, 0 ≤ w y) (y : Y) :
    w y * picked c u v y ≤ w y * picked (chooseAt w u v) u v y := by
  by_cases hh : 0 < w y
  · rw [picked,picked,chooseAt]
    simp only [hh,true_and]
    apply mul_le_mul_of_nonneg_left _ hh.le
    split <;> split <;> linarith
  have he := le_antisymm (le_of_not_gt hh) (hw y)
  simp [he]

theorem terminal_best [Fintype Y] (w u v : Y → ℝ) (c : Y → Prop)
    (hw : ∀ y, 0 ≤ w y) :
    expectation w (picked c u v) ≤ expectation w (picked (chooseAt w u v) u v) :=
  sum_le_sum fun y _ => terminal_point w u v c hw y

theorem stable_choice [Finite Y] {w u v : X → Y → ℝ}
    (hw : ∀ y, ContinuousAt (fun x => w x y) o)
    (hu : ∀ y, 0 < w o y → ContinuousAt (fun x => u x y) o)
    (hv : ∀ y, 0 < w o y → ContinuousAt (fun x => v x y) o)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 o, ∃ l r : Y → ℝ, ∀ y, 0 < w o y →
      (∀ x ∈ U, 0 < w x y ∧ v x y ∈ Icc (v o y-ε) (v o y+ε) ∧
        u x y ∈ Icc (u o y-ε) (u o y+ε)) ∧
      (chooseAt (w o) (u o) (v o) y → r y < l y ∧
        ∀ x ∈ U, l y ≤ v x y ∧ u x y ≤ r y) := by
  let l := fun y => (u o y + 2*v o y)/3
  let r := fun y => (2*u o y + v o y)/3
  let U := {x | ∀ y, 0 < w o y →
    (0 < w x y ∧ v x y ∈ Icc (v o y-ε) (v o y+ε) ∧
      u x y ∈ Icc (u o y-ε) (u o y+ε)) ∧
    (u o y < v o y → l y ≤ v x y ∧ u x y ≤ r y)}
  have hm : U ∈ 𝓝 o := by
    refine eventually_all.mpr fun y => ?_
    by_cases h : 0 < w o y
    · have hp : ∀ᶠ x in 𝓝 o, u o y < v o y → l y ≤ v x y ∧ u x y ≤ r y := by
        by_cases h' : u o y < v o y
        · filter_upwards [(hv y h).eventually (lt_mem_nhds (show l y < v o y by
            unfold l;linarith)), (hu y h).eventually (gt_mem_nhds (show u o y < r y by
            unfold r;linarith))] with x hx hx'
          exact fun _ => ⟨hx.le,hx'.le⟩
        exact Eventually.of_forall fun _ h => (h' h).elim
      filter_upwards [(hw y).eventually (lt_mem_nhds h),hp,
        (hv y h).eventually (Icc_mem_nhds (sub_lt_self _ he) (lt_add_of_pos_right _ he)),
        (hu y h).eventually (Icc_mem_nhds (sub_lt_self _ he) (lt_add_of_pos_right _ he))]
        with x hx ht hv' hu'
      exact fun _ => ⟨⟨hx,hv',hu'⟩,ht⟩
    exact Eventually.of_forall fun _ hh => (h hh).elim
  exact ⟨U,hm,l,r,fun y h => ⟨fun _ hx => (hx y h).1,
    fun hc => ⟨by unfold r l;linarith [hc.2],fun _ hx => (hx y h).2 hc.2⟩⟩⟩


theorem terminal_survival [Fintype Y] (ν : S → ℝ) (K : Y → Matrix S S ℝ)
    (Q U : Y → Matrix S S ℝ) (t : Y → ℝ)
    (hn : Law ν) (hk : ∀ y, Subkernel (K y)) (c : Y → Prop) :
    let w := fun y => alive ν (K y)
    let u := fun y => alive (posterior ν (K y)) (flow (Q y) (t y))
    let v := fun y => alive (posterior ν (K y)) (flow (U y) (t y))
    (∑ y, alive ν (K y * flow (if c y then U y else Q y) (t y))) ≤
      ∑ y, alive ν (K y * flow (if chooseAt w u v y then U y else Q y) (t y)) := by
  dsimp only
  refine sum_le_sum fun y _ => ?_
  rw [continuation hn (hk _),continuation hn (hk _)]
  have hh (P : Prop) : alive (posterior ν (K y)) (flow (if P then U y else Q y) (t y)) =
      if P then alive (posterior ν (K y)) (flow (U y) (t y)) else
        alive (posterior ν (K y)) (flow (Q y) (t y)) := by split <;> rfl
  rw [hh,hh]
  exact terminal_point
    (fun y => alive ν (K y))
    (fun y => alive (posterior ν (K y)) (flow (Q y) (t y)))
    (fun y => alive (posterior ν (K y)) (flow (U y) (t y)))
    c (fun y => (alive_range hn (hk y)).1) y

theorem tie_loss {u v u' v' ε : ℝ} (ht : u = v)
    (hu : u' ∈ Icc (u-ε) (u+ε)) (hv : v' ∈ Icc (v-ε) (v+ε)) :
    max u' v' - u' ≤ 2*ε :=
  sub_le_iff_le_add.mpr (max_le (by linarith [hu.1,hu.2]) (by linarith [hu.1,hv.2]))

theorem new_mass {a T : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (ht : 0 ≤ T)
    (hr : Residual a T R) : switched a T 0 R ≤ a*T := by
  have he := (abs_le.mp (first_jump ha ht hr (left_mem_Icc.mpr zero_le_one))).2
  linarith [add_one_le_exp (-(a*T))]

theorem finite_slack {p f ε : ℝ} (he : ε ∈ Ioo (0:ℝ) (p-f)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x δ : ℝ, x ≤ ε → δ ≤ r →
      f < p - (x + 2*δ) :=
  ⟨(p-f-ε)/4,by linarith [he.2],fun _ _ h h' => by linarith [he.2]⟩

end RenewableSelfRevision.Predictor

