import RenewableSelfRevision.Wiener.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! Reflection on a compact real time interval. The constants concern
the maximum norm on the whole path and on the coordinate vector. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set
abbrev Path (κ : Type*) (T : ℝ) := C(Time T,κ → ℝ)
variable {κ : Type*} [Fintype κ] {T : ℝ} (x : κ → ℝ) (w : Path κ T)

def stop : C(Time T,Path κ T) :=
  ContinuousMap.curry ⟨fun p : Time T × Time T => w (min p.1 p.2),by fun_prop⟩

omit [Fintype κ] in
theorem stop_apply (t s : Time T) : stop w t s = w (min t s) := rfl

omit [Fintype κ] in
theorem first_range (hT : 0 ≤ T) (t : Time T) (j : κ) :
    Set.range (fun s : Set.Iic (lastTime hT) => stop w t s.val j) =
      Set.range (fun s : Set.Iic t => w s.val j) := by
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨⟨min t s.val,mem_Iic.mpr (min_le_left ..)⟩,rfl⟩
  · rintro ⟨s,rfl⟩
    refine ⟨⟨s.val,s.val.property.2⟩,?_⟩
    simp only [stop_apply,min_eq_right (show s.val ≤ t from s.property)]

omit [Fintype κ] in
theorem eval_stop (hT : 0 ≤ T) (t : Time T) :
    reflectionAt x (stop w t) (lastTime hT) = reflectionAt x w t := by
  ext j
  rw [reflectionAt,first_range,stop_apply,min_eq_left (show t ≤ lastTime hT from t.property.2)]
  rfl

theorem time_continuous : Continuous (reflectionAt x w) := by
  rw [continuous_iff_continuousAt]
  intro t
  have ht := t.property.1.trans t.property.2
  rw [show reflectionAt x w =
    (fun p => reflectionAt x p (lastTime ht)) ∘ stop w from
    funext fun _ => (eval_stop x w ht _).symm]
  exact ((reflection_continuous x _).comp (stop w).continuous).continuousAt

def reflect : Path κ T := ⟨_,time_continuous x w⟩

theorem reflect_le (t : Time T) (j : κ) (a : ℝ) :
    reflect x w t j ≤ a ↔ x j+w t j ≤ a ∧ ∀ s : Time T, s ≤ t → w t j-w s j ≤ a := by
  change reflectionAt x w t j ≤ _ ↔ _
  rw [reflectionAt,reflected_le_iff (prefix_bounded w t j)]
  apply and_congr_right
  intro _
  constructor
  · intro h s hs
    exact h _ ⟨⟨s,hs⟩,rfl⟩
  · rintro h _ ⟨s,rfl⟩
    exact h _ s.property

theorem reflect_nonneg (t : Time T) : 0 ≤ reflect x w t := fun j =>
  reflected_nonneg (prefix_bounded w t j) ⟨⟨t,mem_Iic.mpr le_rfl⟩,rfl⟩ _

theorem reflect_dist {v : Path κ T} {δ : ℝ} (y : κ → ℝ) (t : Time T)
    (h : ∀ s : Time T, s ≤ t → dist (w s) (v s) ≤ δ) :
    dist (reflect x w t) (reflect y v t) ≤ dist x y + 2*δ := by
  have hd := dist_nonneg.trans (h t le_rfl)
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  have hi (s : Set.Iic t) : |w s.val j-v s.val j| ≤ δ :=
    (Real.dist_eq _ _).symm.trans_le ((dist_le_pi_dist _ _ j).trans (h _ s.property))
  have hx : |x j-y j| ≤ dist x y := (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist _ _ _)
  rw [Real.dist_eq]
  exact reflected_lipschitz _ _ (prefix_bounded w t j) (prefix_bounded v t j) hx hi ⟨t,mem_Iic.mpr le_rfl⟩

theorem reflect_bound (y : κ → ℝ) (v : Path κ T) :
    dist (reflect x w) (reflect y v) ≤ dist x y + 2*dist w v :=
  (ContinuousMap.dist_le (by positivity)).mpr fun t =>
    reflect_dist x w y t fun s _ => ContinuousMap.dist_apply_le_dist s

end RenewableSelfRevision.Nonlinear
