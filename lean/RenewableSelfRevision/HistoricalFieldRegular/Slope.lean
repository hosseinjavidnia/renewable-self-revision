import RenewableSelfRevision.HistoricalFieldRegular.Normal
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X : Type*} [TopologicalSpace X] {f g : Form X ι}

variable [DecidableEq ι] {i : ι} {u v : Form X ι}

omit [Fintype ι] [TopologicalSpace X] in
theorem D.mul (h : D i f g) (k : D i u v) : D i (f*u) (g*u+f*v) := fun x y s =>
  (h x y s).mul (k x y s)
omit [Fintype ι] [TopologicalSpace X] in
theorem D.add (h : D i f g) (k : D i u v) : D i (f+u) (g+v) := fun x y s =>
  (h x y s).add (k x y s)
omit [Fintype ι] [TopologicalSpace X] in
theorem D.const (c : X → ℝ) : D i (fun p => c p.1) 0 :=
  fun x _ s => hasDerivAt_const s (c x)
omit [Fintype ι] [TopologicalSpace X] in
theorem D.variable (i : ι) : D (X:=X) i (fun p => p.2 i) 1 :=
  fun _ y s => by simpa [PDE.shift] using (hasDerivAt_id' s).const_add (y i)

theorem slope {b w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (factor b w) (factor b w x * ((b-x)*w⁻¹)) x := by
  have H := ((((((hasDerivAt_id' x).sub_const b).pow 2).neg).div_const
    (2*w)).exp).const_mul (√(2*π*w))⁻¹
  convert H using 1
  simp only [factor,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

variable (b v₀ : X → ι → ℝ)
def score (i : ι) (p : X × (ι → ℝ)) := (b p.1 i - p.2 i) * (v₀ p.1 i)⁻¹

omit [TopologicalSpace X] in
theorem normalD (hv : ∀ x j, 0 < v₀ x j) (i : ι) :
    D i (N b v₀) (N b v₀ * score b v₀ i) := by
  intro x y s
  let a := ∏ j ∈ Finset.univ.erase i, factor (b x j) (v₀ x j) (y j)
  have he (u) : N b v₀ (x,PDE.shift i u y) = factor (b x i) (v₀ x i) (y i + u) * a := by
    unfold N
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [PDE.shift]
    apply Finset.prod_congr rfl
    intro j hj
    simp [PDE.shift,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have h := ((slope (b:=b x i) (hv x i) (y i+s)).comp s
    ((hasDerivAt_id' s).const_add (y i))).mul_const a
  simp only [Pi.mul_apply,he]
  convert h using 1
  simp [score,PDE.shift]
  ring

omit [Fintype ι] [TopologicalSpace X] in
theorem scoreD (i : ι) : D i (score b v₀ i) (fun p => - (v₀ p.1 i)⁻¹) := by
  intro x y s
  simpa [score,PDE.shift] using (((hasDerivAt_id' s).const_add (y i)).const_sub
    (b x i)).mul_const (v₀ x i)⁻¹

end RenewableSelfRevision.HistoricalFieldRegular
