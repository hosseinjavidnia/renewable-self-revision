import RenewableSelfRevision.Energy.Wall
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! States live in real L² on the full Euclidean coordinate space.
Outside the chosen orthant they will vanish. Region masks and translations
are genuine linear operators on equivalence classes. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
abbrev Space (ι : Type*) [Fintype ι] := Lp ℝ 2 (volume : Measure (ι → ℝ))
variable {G D : Set (ι → ℝ)} (hG : MeasurableSet G) (f g : Space ι)

def cut (hG : MeasurableSet G) (f : Space ι) : Space ι :=
  ((Lp.memLp f).indicator hG).toLp _

theorem cut_ae : ⇑(cut hG f) =ᵐ[volume] G.indicator f :=
  ((Lp.memLp f).indicator hG).coeFn_toLp

theorem cut_norm : ‖cut hG f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae hG f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

def mask (hG : MeasurableSet G) : Space ι →L[ℝ] Space ι :=
  LinearMap.mkContinuous
    ({ toFun := cut hG
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [cut_ae hG f,cut_ae hG g,cut_ae hG (f+g),
           Lp.coeFn_add f g,Lp.coeFn_add (cut hG f) (cut hG g)] with x hf hg hl ha hr
         rw [hl,hr,Pi.add_apply,hf,hg]
         by_cases hx : x ∈ G
         · simp only [indicator_of_mem hx,ha]
           rfl
         · simp [hx]
       map_smul' := by
         intro r f
         simp only [RingHom.id_apply]
         apply Lp.ext
         filter_upwards [cut_ae hG f,cut_ae hG (r • f),
           Lp.coeFn_smul r f,Lp.coeFn_smul r (cut hG f)] with x hf hl ha hr
         rw [hl,hr,Pi.smul_apply,hf]
         by_cases hx : x ∈ G <;> simp [hx,ha] } : Space ι →ₗ[ℝ] Space ι)
    1 (fun x => (cut_norm hG x).trans_eq (one_mul _).symm)

theorem mask_ae : ⇑(mask hG f) =ᵐ[volume] G.indicator f := cut_ae hG f
theorem mask_norm : ‖mask hG f‖ ≤ ‖f‖ := cut_norm hG f

def supported (G : Set (ι → ℝ)) (f : Space ι) :=
  ∀ᵐ x ∂volume, x ∉ G → f x = 0

theorem mask_iff : mask hG f = f ↔ supported G f := by
  constructor
  · intro h
    have he := mask_ae hG f
    rw [h] at he
    filter_upwards [he] with x hx hn
    exact hx.trans (indicator_of_notMem hn _)
  · intro h
    apply Lp.ext
    filter_upwards [mask_ae hG f,h] with x hx hn
    by_cases h' : x ∈ G <;> simp [hx,h',hn]

theorem inner_eq : ⟪f,g⟫ = ∫ x, f x*g x := by
  rw [L2.inner_def]
  simp [mul_comm]

theorem norm_sq : ‖f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_eq]
  simp only [sq]

theorem symmetric_mask : ⟪mask hG f,g⟫ = ⟪f,mask hG g⟫ := by
  rw [inner_eq,inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [mask_ae hG f,mask_ae hG g] with x hf hg
  by_cases hx : x ∈ G <;> simp [hf,hg,hx]

theorem mask_join (hD : MeasurableSet D) (h : G ⊆ D) :
    mask hG (mask hD f) = mask hG f := by
  apply Lp.ext
  filter_upwards [mask_ae hG (mask hD f),mask_ae hD f,mask_ae hG f] with x hl hr hm
  by_cases hx : x ∈ G
  · simp [hl,hr,hm,hx,h hx]
  · simp [hl,hm,hx]

theorem split_mask : mask hG f + mask hG.compl f = f := by
  apply Lp.ext
  filter_upwards [mask_ae hG f,mask_ae hG.compl f,
    Lp.coeFn_add (mask hG f) (mask hG.compl f)] with x hl hr he
  rw [he,Pi.add_apply,hl,hr]
  by_cases hx : x ∈ G <;> simp [hx]

theorem ortho : ⟪mask hG f,mask hG.compl g⟫ = 0 := by
  rw [inner_eq,← integral_zero (α:=ι → ℝ) (G:=ℝ) (μ:=volume)]
  refine integral_congr_ae ?_
  filter_upwards [mask_ae hG f,mask_ae hG.compl g] with x hl hr
  by_cases hx : x ∈ G <;> simp [hl,hr,hx]

theorem split_norm : ‖mask hG f‖^2 + ‖mask hG.compl f‖^2 = ‖f‖^2 := by
  calc
    _ = ‖mask hG f + mask hG.compl f‖^2 := by rw [norm_add_sq_real,ortho]; ring
    _ = _ := by rw [split_mask]

end RenewableSelfRevision.Energy
