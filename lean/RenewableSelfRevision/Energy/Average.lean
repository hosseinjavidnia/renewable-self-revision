import RenewableSelfRevision.Energy.Coordinate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Compactness will follow by averaging a small forward translation.
Pair against a translated indicator and use Fubini on actual Lebesgue space. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G D : Set (ι → ℝ)}
  (hG : IsCompact G) (f g : Space ι)

def oneOn {G : Set (ι → ℝ)} (hG : IsCompact G) : Space ι :=
  indicatorConstLp 2 hG.measurableSet hG.measure_lt_top.ne 1

theorem one_ae : ⇑(oneOn hG) =ᵐ[volume] G.indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

theorem one_norm_sq : ‖oneOn hG‖^2 = volume.real G := by
  rw [norm_sq,← setIntegral_one_eq_measureReal,
    ← integral_indicator hG.measurableSet]
  apply integral_congr_ae
  filter_upwards [one_ae hG] with x hx
  by_cases h : x ∈ G <;> simp [hx,h]

theorem integrable_cut (hf : supported G f) (hG : IsCompact G) :
    Integrable f volume := by
  refine ((Lp.memLp f).integrable_mul (Lp.memLp (oneOn hG))).congr ?_
  filter_upwards [one_ae hG,hf] with x hx he
  rw [Pi.mul_apply,hx]
  by_cases h : x ∈ G <;> simp [h,he]

theorem box_inner (x : ι → ℝ) :
    (∫ v in G, f (x+v)) = ⟪f,move (-x) (oneOn hG)⟫ := by
  rw [← move_adj x f (oneOn hG)] -- use the inverse translation
  rw [inner_eq,← integral_indicator hG.measurableSet]
  apply integral_congr_ae
  filter_upwards [move_ae x f,one_ae hG] with v hv h
  by_cases ha : v ∈ G <;> simp [ha,hv,h,add_comm v x]

theorem swap (hD : IsCompact D) (hf : supported D f) (hg : supported D g) :
    (∫ v in G, ⟪g,move v f⟫) = ∫ x, g x * ⟪f,move (-x) (oneOn hG)⟫ := by
  let k := fun (x v : ι → ℝ) => G.indicator (fun y => g x * f (x+y)) v
  have h : Integrable (Function.uncurry k) (volume.prod volume) := by
    have he := (measurePreserving_prod_add volume volume).integrable_comp_of_integrable
      ((integrable_cut _ hg hD).mul_prod (integrable_cut _ hf hD))
    refine (he.indicator (hG.measurableSet.preimage measurable_snd)).congr ?_
    apply Eventually.of_forall
    rintro ⟨x,v⟩
    by_cases h' : v ∈ G <;> simp [k,h',Function.uncurry]
  rw [← integral_indicator hG.measurableSet]
  refine Eq.trans ?_ ((integral_integral_swap h).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ G
    · rw [indicator_of_mem hv,inner_eq]
      apply integral_congr_ae
      filter_upwards [move_ae v f] with x he
      simp [k,hv,he]
    · simp [k,hv]
  · apply integral_congr_ae
    filter_upwards with x
    rw [← box_inner,← integral_const_mul]
    exact integral_indicator hG.measurableSet
end RenewableSelfRevision.Energy
