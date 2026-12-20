import RenewableSelfRevision.Trace.Epigraph

/-! Unbounded price minimax by strict separation in the finite mark space. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Set Filter Topology
open scoped InnerProductSpace
variable {F ι V H : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : Data F ι) (L : (ι → ℝ) →ₗ[ℝ] V) (A : V →ₗ[ℝ] H)

omit [Fintype ι] in
theorem square_complete (z : V) (f : F) (w : H) :
    primal D f w + ⟪L (D.trace f) - A.adjoint w,z⟫_ℝ/2 =
      dual D L A z f + ‖w - (2:ℝ) • A z‖ ^2 / 8 := by
  rw [primal, dual, inner_sub_left, LinearMap.adjoint_inner_left,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

omit [Fintype ι] in
theorem weak_dual (z : V) (f : F) (w : H) (hw : L (D.trace f) = A.adjoint w) :
    dual D L A z f ≤ primal D f w := by
  have hh := square_complete D L A z f w
  rw [hw,sub_self,inner_zero_left,zero_div,add_zero] at hh
  linarith [sq_nonneg ‖w - (2:ℝ) • A z‖]

theorem separated {d : ℝ} (hd : (0,d) ∉ epi D L A) :
    ∃ z : V, ∃ t : ℝ, d < t ∧ ∀ f, t ≤ dual D L A z f := by
  obtain ⟨G,u,hu,hG⟩ :=
    geometric_hahn_banach_point_closed (epi_convex D L A) (epi_closed D L A) hd
  let α := G (0,1)
  have he (r : ℝ) : G (0,r) = r*α := by
    change _ = r • G (0,1)
    rw [← map_smul]
    simp
  rw [he] at hu
  obtain ⟨g,hg⟩ := D.interior
  have hr : L (D.trace g) - A.adjoint 0 = 0 := by simp [hg]
  have hgt := hG (0,primal D g (0:H)) ⟨g,0,hr,le_rfl⟩
  rw [he] at hgt
  have hlt : d < primal D g (0:H) := by
    by_contra! h
    exact hd ⟨g,0,hr,h⟩
  have ha : 0 < α := by
    by_contra! h
    exact (hu.trans hgt).not_ge (mul_le_mul_of_nonpos_right hlt.le h)
  let v := (InnerProductSpace.toDual ℝ V).symm (G.comp (ContinuousLinearMap.inl ℝ V ℝ))
  let z := (2 / α) • v
  refine ⟨z,u/α,(lt_div_iff₀ ha).mpr hu,?_⟩
  intro f
  let w := (2:ℝ) • A z
  let r := L (D.trace f) - A.adjoint w
  have h := hG (r,primal D f w) ⟨f,w,rfl,le_rfl⟩
  have hg' : G (r,0) = ⟪r,v⟫_ℝ := by
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
    rfl
  rw [show (r,primal D f w) = (r,0) + (0,primal D f w) by simp, map_add,hg',he] at h
  have hc := square_complete D L A z f w
  change _ + ⟪r,(2 / α) • v⟫_ℝ/2 = _ + ‖w-w‖^2/8 at hc
  rw [real_inner_smul_right,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hc
  rw [← hc,div_le_iff₀ ha]
  exact h.le.trans (le_of_eq (by field_simp; ring))

theorem minimax {price : V → ℝ} (hprice : ∀ z, IsGLB (range (dual D L A z)) (price z)) :
    IsLeast {q | ∃ f w, L (D.trace f) = A.adjoint w ∧ primal D f w = q} (⨆ z, price z) := by
  have hw (f : F) (w : H) (h : L (D.trace f) = A.adjoint w) (z : V) :
      price z ≤ primal D f w :=
    ((hprice z).1 (mem_range_self f)).trans (weak_dual D L A z f w h)
  have hb : BddAbove (range price) := by
    obtain ⟨g,hg⟩ := D.interior
    refine ⟨primal D g (0:H),?_⟩
    rintro _ ⟨z,rfl⟩
    exact hw g 0 (by simp [hg]) z
  have hc : (0,⨆ z, price z) ∈ epi D L A := by
    by_contra h
    obtain ⟨z,t,ht,h⟩ := separated D L A h
    apply ht.not_ge
    refine le_trans ((hprice z).2 ?_) (le_ciSup hb z)
    rintro _ ⟨f,rfl⟩
    exact h f
  obtain ⟨f,w,hf,hq⟩ := hc
  have hh := sub_eq_zero.mp hf
  refine ⟨⟨f,w,hh,le_antisymm hq (ciSup_le (hw f w hh))⟩,?_⟩
  rintro _ ⟨g,y,hy,rfl⟩
  exact ciSup_le (hw g y hy)



end RenewableSelfRevision.Trace
