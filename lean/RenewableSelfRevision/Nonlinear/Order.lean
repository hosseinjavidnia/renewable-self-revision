import RenewableSelfRevision.Nonlinear.Convergence

/-! Initial-state hypotheses for arbitrary common driving signals.
The boundary inequalities below are sufficient, not required by the
definition of an ordered nonexpanding flow. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {h c : ℝ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {x y : κ → ℝ}

def Ordered (b : (κ → ℝ) → (κ → ℝ)) :=
  ∀ {T : ℝ} (x y : κ → ℝ) (w : Path κ T), 0 ≤ x → x ≤ y →
    ∀ t, flow b x w t ≤ flow b y w t

def Nonexpansive (b : (κ → ℝ) → (κ → ℝ)) :=
  ∀ {T : ℝ} (x y : κ → ℝ) (w : Path κ T), 0 ≤ x → 0 ≤ y →
    dist (flow b x w) (flow b y w) ≤ dist x y

def Cooperative (b : (κ → ℝ) → (κ → ℝ)) :=
  ∀ x y, 0 ≤ x → x ≤ y → ∀ i, x i = y i → b x i ≤ b y i

def Shift (b : (κ → ℝ) → (κ → ℝ)) :=
  ∀ x, 0 ≤ x → ∀ c : ℝ, 0 ≤ c → b (fun i => x i+c) ≤ b x

def step (b : (κ → ℝ) → (κ → ℝ)) (h : ℝ) (u x : κ → ℝ) :=
  (0 : κ → ℝ) ⊔ (x + u + h • b x)

omit [Fintype κ] in
theorem step_apply (b : (κ → ℝ) → (κ → ℝ)) (h : ℝ) (u x : κ → ℝ) (i : κ) :
    step b h u x i = max 0 (x i + u i + h * b x i) := rfl

theorem drift_order (hb : LipschitzWith K b) (ho : Cooperative b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (i : κ) :
    b x i ≤ b y i + K * (y i-x i) := by
  let z := fun j => if i=j then x i else y j
  have hxz : x ≤ z := by
    intro j
    by_cases h : i=j
    · subst j
      simp [z]
    · simpa [z,h] using hxy j
  have hd : dist z y ≤ y i-x i := by
    refine (dist_pi_le_iff (sub_nonneg.mpr (hxy i))).mpr fun j => ?_
    by_cases h : i=j
    · subst j
      simp [z,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hxy i))]
    · simpa [z,h] using sub_nonneg.mpr (hxy i)
  have he := coord ((hb.dist_le_mul z y).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)) i
  linarith [ho x z hx hxz i (by simp [z]),(abs_le.mp he).2]

theorem step_order (hb : LipschitzWith K b) (ho : Cooperative b)
    (hh : 0 ≤ h) (hk : h*K ≤ 1) (u : κ → ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    step b h u x ≤ step b h u y := by
  intro i
  rw [step_apply,step_apply]
  refine max_le_max le_rfl ?_
  linarith [mul_le_mul_of_nonneg_left (drift_order hb ho hx hxy i) hh,
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hxy i))]

omit [Fintype κ] in
theorem step_shift (hs : Shift b) (hh : 0 ≤ h) (u : κ → ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (i : κ) : step b h u (fun j => x j+c) i ≤ step b h u x i + c := by
  rw [step_apply,step_apply]
  refine max_le (add_nonneg (le_max_left ..) hc) ?_
  linarith [mul_le_mul_of_nonneg_left (hs _ hx c hc i) hh,le_max_right (0:ℝ) (x i+u i+h*b x i)]

theorem step_dist (hb : LipschitzWith K b) (ho : Cooperative b) (hs : Shift b)
    (hh : 0 ≤ h) (hk : h*K ≤ 1) (u : κ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (step b h u x) (step b h u y) ≤ dist x y := by
  have he : x ≤ fun i => y i + dist x y := fun i => by
    linarith [(abs_le.mp (coord (le_refl (dist x y)) i)).2]
  have he' : y ≤ fun i => x i + dist x y := fun i => by
    linarith [(abs_le.mp (coord (le_refl (dist x y)) i)).1]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  have h1 := (step_order hb ho hh hk u hx he i).trans (step_shift hs hh u hy dist_nonneg i)
  have h2 := (step_order hb ho hh hk u hy he' i).trans (step_shift hs hh u hx dist_nonneg i)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

end RenewableSelfRevision.Nonlinear
