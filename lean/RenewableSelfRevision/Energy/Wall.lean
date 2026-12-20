import RenewableSelfRevision.Energy.Gradient

/-! Quadratic flux through a full face. Discrete and limiting estimates
control the trace without requiring pointwise values of an L² function. -/
noncomputable section
namespace RenewableSelfRevision.Energy.Orbit
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (U : Orbit H) {l : Filter I} {h : I → ℝ} {u : I → H} {x y : H} {M t : ℝ}

def strip (t : ℝ) (x : H) := (‖x‖^2 - ‖U.S t x‖^2)/t
def face (x y : H) := -2 * ⟪y,x⟫

omit [CompleteSpace H] in
theorem strip_nn (ht : 0 ≤ t) (x : H) : 0 ≤ U.strip t x :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (U.contract _ _) _)) ht

omit [CompleteSpace H] in
theorem step (ht : 0 < t) (x : H) : t • U.slope t x + x = U.S t x := by
  simp [slope,smul_inv_smul₀ ht.ne']

omit [CompleteSpace H] in
theorem strip_eq (ht : 0 < t) (x : H) :
    U.strip t x = face x (U.slope t x) - t * ‖U.slope t x‖ ^ 2 := by
  unfold strip face
  rw [← U.step ht x,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht]
  field_simp
  ring

omit [CompleteSpace H] in
theorem face_le (x y : H) : face x y ≤ 2*‖y‖*‖x‖ := by
  have hh := (abs_le.mp (abs_real_inner_le_norm y x)).1
  unfold face
  linarith

omit [CompleteSpace H] in
theorem strip_le (ht : 0 < t) (x : H) :
    U.strip t x ≤ 2*‖U.slope t x‖*‖x‖ := by
  rw [U.strip_eq ht]
  exact (sub_le_self _ (mul_nonneg ht.le (sq_nonneg _))).trans (face_le ..)

theorem face_limit (hg : U.Grad x y) :
    Tendsto (fun t => U.strip t x) (𝓝[>] (0:ℝ)) (𝓝 (face x y)) := by
  have hd := U.grad_limit hg
  have hh := ((hd.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=x))).const_mul (-2)).sub
    ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) tendsto_id).mul (hd.norm.pow 2))
  simp only [zero_mul,sub_zero] at hh
  refine Tendsto.congr' ?_ hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (U.strip_eq ht x).symm

theorem face_nn (hg : U.Grad x y) : 0 ≤ face x y :=
  ge_of_tendsto (U.face_limit hg) (eventually_mem_nhdsWithin.mono fun _ ht =>
    U.strip_nn (le_of_lt ht) _)

omit [CompleteSpace H] in
theorem strip_weak (hh : Tendsto h l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 x))
    (hw : Weak (fun i => U.slope (h i) (u i)) l y)
    (hb : ∀ᶠ i in l, ‖U.slope (h i) (u i)‖ ≤ M) :
    Tendsto (fun i => U.strip (h i) (u i)) l (𝓝 (face x y)) := by
  have he : Tendsto (fun i => h i * ‖U.slope (h i) (u i)‖^2) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun i => h i * M^2) l (𝓝 0) by
      simpa using (hh.mono_right nhdsWithin_le_nhds).mul_const (M^2))
    · filter_upwards [hh.eventually self_mem_nhdsWithin] with i hi
      exact mul_nonneg (le_of_lt hi) (sq_nonneg _)
    · filter_upwards [hh.eventually self_mem_nhdsWithin,hb] with i hi hi'
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi' 2) (le_of_lt hi)
  have hc := ((hw.innerStrong hb hu).const_mul (-2)).sub he
  rw [sub_zero] at hc
  refine Tendsto.congr' ?_ hc
  filter_upwards [hh.eventually self_mem_nhdsWithin] with i hi
  exact (U.strip_eq hi _).symm
end RenewableSelfRevision.Energy.Orbit
