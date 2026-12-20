import RenewableSelfRevision.TraceWalk.Reversible
import RenewableSelfRevision.TraceWalk.Physical

/-! Synchronize both cuts without a floor error, along a cofinal mesh.
The discrete identity itself holds for all lengths. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v m : ι → ℝ) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ)
variable {T x G} {γ : ℝ} (hv : ∀ i, 0 < v i) (ht : 0 < T)
  (hg : Joint.Geometry G γ) (hD : Diagonal v D) (i : ι) {ε : ℝ} (he : 0 < ε)

def mesh (v : ι → ℝ) (T : ℝ) (n : ℕ) := Real.sqrt (((n:ℝ)+1)/(T * clock v))

include hv ht in
theorem mesh_pos (n : ℕ) : 0 < mesh v T n := by
  have hc := clock_pos v hv
  unfold mesh
  positivity

include hv ht in
theorem mesh_tendsto : Tendsto (mesh v T) atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(T*clock v)) atTop atTop :=
    (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 from le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).atTop_div_const (mul_pos ht (clock_pos v hv))
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually (eventually_ge_atTop (b^2))] with n hn
  exact Real.le_sqrt_of_sq_le hn

include hv ht in
theorem mesh_time (n : ℕ) :
    horizon T (scale v (mesh v T n)) = n+1 ∧
    horizon (T+T) (scale v (mesh v T n)) = (n+1)+(n+1) := by
  have hc := clock_pos v hv
  have hh : (scale v (mesh v T n))^2 * T = n+1 := by
    rw [scale,mul_pow,Real.sq_sqrt hc.le,mesh,Real.sq_sqrt (by positivity)]
    field_simp
  rw [horizon,horizon,mul_add,hh,← Nat.cast_add_one,← Nat.cast_add,Nat.floor_natCast,
    Nat.floor_natCast]
  exact ⟨rfl,rfl⟩

def mid (ht : 0 < T) : Time (T+T) := ⟨T,ht.le,le_add_of_nonneg_right ht.le⟩

def reach (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (G : Set (ι → ℝ)) (T : ℝ) (x : ι → ℝ) :=
  (Wiener.window D T).real (Wiener.reflectedEvent T G x)

def glance (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) (G : Set (ι → ℝ))
    (ht : 0 < T) (i : ι) (ε : ℝ) (x : ι → ℝ) :=
  (Wiener.window D (T+T)).real (strip G x (mid ht) i ε)

include hv ht hD hg

theorem reach_limit (hx : 0 ≤ x) (hi : Room G x) :
    Tendsto (fun n => mass v 0 G (mesh v T n) (n+1) x)
      atTop (𝓝 (reach D G T x)) := by
  have hh := converge v 0 hv ht.le hg hx hi
  rw [target_eq D v 0 hv hD hg ht.le,tilted_zero] at hh
  refine (hh.comp (mesh_tendsto v hv ht)).congr (fun n => ?_)
  rw [Function.comp_apply,(mesh_time v hv ht n).1]

include he in
theorem glance_limit (hx : 0 ≤ x) (hi : Room G x) :
    Tendsto (fun n => via v G (mesh v T n) hv i ε (n+1) (n+1) x)
      atTop (𝓝 (glance D G ht i ε x)) := by
  have hh := checked_limit v hv (mid ht) i hx hg hi ht he
  rw [same_window v (noise v hv) D (walk_diagonal v hv) hD] at hh
  refine (hh.comp (mesh_tendsto v hv ht)).congr (fun n => ?_)
  rw [Function.comp_apply,(mesh_time v hv ht n).2,show (mid ht).val = T from rfl,
    (mesh_time v hv ht n).1]
  rfl

end RenewableSelfRevision.TraceWalk
