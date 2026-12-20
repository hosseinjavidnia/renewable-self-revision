import RenewableSelfRevision.Nonlinear.Compare
import RenewableSelfRevision.Coefficient.PressureLimit

/-! Compact-window survival, its weighted mass and the constant-drift
identity. No nonsingularity of the joint process enters these identities. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory
open scoped NNReal Classical
variable {κ ι E : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)} {T : ℝ}

def live (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (T : ℝ) (x : κ → ℝ) :=
  {w : Path κ T | ∀ t, flow b x w t ∈ G}

theorem flow_path (hb : LipschitzWith K b) (x : κ → ℝ) :
    Continuous (fun w : Path κ T => flow b x w) :=
  (flow_continuous hb).comp (continuous_const.prodMk continuous_id)

theorem live_closed (hb : LipschitzWith K b) (hG : IsClosed G) (T : ℝ) (x : κ → ℝ) :
    IsClosed (live b G T x) := by
  rw [live,setOf_forall]
  exact isClosed_iInter fun t => hG.preimage ((continuous_eval_const t).comp (flow_path hb x))

def plus (b : (κ → ℝ) → (κ → ℝ)) (m : κ → ℝ) (x : κ → ℝ) := b x + m

theorem plus_lipschitz (hb : LipschitzWith K b) (m : κ → ℝ) :
    LipschitzWith K (plus b m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [plus,plus,dist_add_right]
  exact hb.dist_le_mul x y

theorem plus_integ (hb : LipschitzWith K b) (m : κ → ℝ) (v : Path κ T) :
    integ (plus b m) v = integ b v + restrictPath T (line m) := by
  apply ContinuousMap.ext
  intro t
  have hf : Continuous (fun s => b (extend v s)) := hb.continuous.comp (extend v).continuous
  rw [integ_apply _ _ (plus_lipschitz hb _).continuous,ContinuousMap.add_apply,
    integ_apply _ _ hb.continuous]
  simp only [plus,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero]
  rfl

theorem center_translate (m : κ → ℝ) (w : Path κ T) :
    center (translate T m w) = center w + restrictPath T (line m) := by
  apply ContinuousMap.ext
  intro t
  have ht := t.property.1.trans t.property.2
  rw [center_apply,ContinuousMap.add_apply,center_apply,extend_mem _ _ ⟨le_rfl,ht⟩,
    extend_mem _ _ ⟨le_rfl,ht⟩]
  simp only [translate,ContinuousMap.add_apply,restrictPath,ContinuousMap.coe_mk,line,timePoint]
  simp
  abel

theorem flow_translate (hb : LipschitzWith K b) (m x : κ → ℝ) (w : Path κ T) :
    flow b x (translate T m w) = flow (plus b m) x w := by
  apply flow_unique _ _ _ (plus_lipschitz hb m)
  let v := flow b x (translate T m w)
  change reflect x (center w+integ (plus b m) v) = v
  rw [plus_integ hb,show center w + (integ b v + restrictPath T (line m)) =
    center (translate T m w) + integ b v by rw [center_translate]; abel]
  exact solve x _ hb

theorem ordered_plus (hb : LipschitzWith K b) (ho : Ordered b) (m : κ → ℝ) :
    Ordered (plus b m) := by
  intro _ x y w hx hy t
  rw [← flow_translate hb,← flow_translate hb]
  exact ho x y _ hx hy _

theorem nonexpansive_plus (hb : LipschitzWith K b) (ho : Nonexpansive b) (m : κ → ℝ) :
    Nonexpansive (plus b m) := by
  intro _ x y w hx hy
  rw [← flow_translate hb,← flow_translate hb]
  exact ho x y _ hx hy

def prob (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (T : ℝ) :=
  (window D T).real (live b G T 0)

def loss (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) :=
  ⨆ t : Ioi (0:ℝ), -log (prob D b G t.val)/t.val

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))

def mass (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (g : E →L[ℝ] ℝ) (T : ℝ) :=
  if hT : 0 ≤ T then
    ∫ w in project X T ⁻¹' live b G T 0, terminalWeight hT g w ∂window L T
  else 0

def pressure (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (g : E →L[ℝ] ℝ) :=
  ⨅ t : Ioi (0:ℝ), log (mass L X b G g t.val)/t.val

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem mass_eq (hT : 0 ≤ T) (g : E →L[ℝ] ℝ) :
    mass L X b G g T =
      ∫ w in project X T ⁻¹' live b G T 0, terminalWeight hT g w ∂window L T :=
  dif_pos hT

theorem mass_identity [DecidableEq ι] [CompleteSpace E]
    (hb : LipschitzWith K b) (hG : IsClosed G) (hT : 0 ≤ T) (g : E →L[ℝ] ℝ) :
    mass L X b G g T = exp (T*(energy L g:ℝ)/2) *
      prob (X.comp L) (plus b (X (drift L g))) G T := by
  rw [mass_eq L X hT,projected_event L X hT g (live_closed hb hG _ _).measurableSet,prob]
  have he (m : κ → ℝ) : translate T m ⁻¹' live b G T 0 = live (plus b m) G T 0 := by
    ext w
    simp only [mem_preimage,live,mem_setOf,flow_translate hb]
  rw [he]

end RenewableSelfRevision.Nonlinear
