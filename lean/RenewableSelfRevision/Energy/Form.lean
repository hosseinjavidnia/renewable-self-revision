import RenewableSelfRevision.Energy.Rellich
import Mathlib.MeasureTheory.Function.LpOrder

/-! The form domain has a one-sided strong L² derivative in every
axis of the nonnegative orthant after extension by zero off the region.
The carrier, support and sign live in actual Lebesgue space. -/
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι I : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {l : Filter I} {K : ℝ} {v : ι → ℝ}

structure Trial (G : Set (ι → ℝ)) where
  amp : Space ι
  diff : ι → Space ι
  support : supported G amp
  unit : ‖amp‖ = 1
  nn : 0 ≤ amp
  deriv : ∀ i, (coord i).Grad amp (diff i)

def energy (v : ι → ℝ) (d : ι → Space ι) := ∑ i, v i / 2 * ‖d i‖ ^ 2
def trace (f : Space ι) (d : ι → Space ι) (i : ι) := Orbit.face f (d i)
def cost (v : ι → ℝ) (g : Trial G) := energy v g.diff
def surface (g : Trial G) := trace g.amp g.diff

theorem trace_observed (ho : G ⊆ quadrant ι) (g : Trial G) (i : ι) :
    Tendsto (fun h => (∫ x in wall i h, (g.amp x)^2)/h) (𝓝[>] (0:ℝ)) (𝓝 (surface g i)) :=
  strip_limit i (g.support.mono ho) (g.deriv i)

theorem energy_nn (hv : ∀ i, 0 < v i) (d : ι → Space ι) : 0 ≤ energy v d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (half_pos (hv i)).le (sq_nonneg _)

theorem grad_bound (hv : ∀ i, 0 < v i) {d : ι → Space ι} (h : energy v d ≤ K) (j : ι) :
    ‖d j‖ ≤ Real.sqrt (K / (v j / 2)) := by
  have hh : v j / 2 * ‖d j‖^2 ≤ K := (Finset.single_le_sum
    (f:=fun i => v i / 2 * ‖d i‖^2) (fun i _ => mul_nonneg (half_pos (hv i)).le
    (sq_nonneg _)) (Finset.mem_univ j)).trans h
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' (half_pos (hv j))).mpr hh)

theorem bounded_derivs (hv : ∀ i, 0 < v i) (K : ℝ) :
    ∃ C, ∀ d : ι → Space ι, energy v d ≤ K → ∀ i, ‖d i‖ ≤ C := by
  exact ⟨∑ j, Real.sqrt (K / (v j / 2)),fun _ h i => (grad_bound hv h i).trans
    (Finset.single_le_sum (f:=fun j => Real.sqrt (K / (v j / 2)))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i))⟩

theorem weak_energy {d : I → ι → Space ι} {y : ι → Space ι} [l.NeBot]
    {a : I → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ j, Weak (fun i => d i j) l (y j))
    (ha : Tendsto a l (𝓝 K)) (hh : ∀ᶠ i in l, energy v (d i) ≤ a i) :
    energy v y ≤ K := by
  let b := fun i j => v j/2 * (2*⟪d i j,y j⟫ - ‖y j‖^2)
  have he : Tendsto (fun i => ∑ j, b i j) l (𝓝 (energy v y)) := by
    refine tendsto_finset_sum _ (fun j _ => ?_)
    have ht := (((hw j (y j)).const_mul 2).sub_const (‖y j‖^2)).const_mul (v j/2)
    rw [real_inner_self_eq_norm_sq,show 2*‖y j‖^2 - ‖y j‖^2 = ‖y j‖^2 by ring] at ht
    exact ht
  apply le_of_tendsto_of_tendsto he ha
  filter_upwards [hh] with i hi
  refine le_trans (Finset.sum_le_sum ?_) hi
  intro j _
  apply mul_le_mul_of_nonneg_left _ (half_pos (hv j)).le
  have ht := sq_nonneg ‖d i j-y j‖
  rw [norm_sub_sq_real] at ht
  linarith

theorem weak_trace {d : I → ι → Space ι} {y : ι → Space ι}
    {x : I → Space ι} {f : Space ι} {C : ℝ}
    (hw : ∀ j, Weak (fun i => d i j) l (y j))
    (hb : ∀ᶠ i in l, ∀ j, ‖d i j‖ ≤ C) (hx : Tendsto x l (𝓝 f)) :
    Tendsto (fun i => trace (x i) (d i)) l (𝓝 (trace f y)) :=
  tendsto_pi_nhds.mpr fun j =>
    ((hw j).innerStrong (hb.mono fun _ h => h j) hx).const_mul (-2)

theorem trial_limit (hG : IsCompact G) (ho : G ⊆ quadrant ι) (hv : ∀ i, 0 < v i)
    (l : Ultrafilter I) (u : I → Trial G) (hb : ∀ᶠ i in (l : Filter I), cost v (u i) ≤ K) :
    ∃ f : Trial G, Tendsto (fun i => (u i).amp) l (𝓝 f.amp) ∧
      Tendsto (fun i => surface (u i)) l (𝓝 (surface f)) ∧
      ∀ a : I → ℝ, ∀ c, Tendsto a l (𝓝 c) → (∀ᶠ i in (l : Filter I), cost v (u i) ≤ a i) →
        cost v f ≤ c := by
  obtain ⟨C,hC⟩ := bounded_derivs hv K
  let x := fun i => (u i).amp
  let d := fun i => (u i).diff
  have ha : ∀ᶠ i in (l : Filter I), ‖x i‖ ≤ 1 :=
    Eventually.of_forall fun i => (u i).unit.le
  have hd : ∀ᶠ i in (l : Filter I), ∀ j, ‖d i j‖ ≤ C := hb.mono fun _ h => hC _ h
  obtain ⟨g,_,hg⟩ := weak_ball l ha
  have hc : Controlled x l := controlled_of_bounds
    (hd.mono fun i h j => ⟨_,(u i).deriv j,h j⟩)
  obtain ⟨hs,ht⟩ := weak_strong hG ho (Eventually.of_forall fun i => (u i).support) hg ha hc
  choose D _ hD using fun j => weak_ball l
    (u:=fun i => d i j) (hd.mono fun _ h => h j)
  have hn : ‖g‖ = 1 := tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr
    fun i => (u i).unit.symm)
  have he : 0 ≤ g := ge_of_tendsto ht (Eventually.of_forall fun i => (u i).nn)
  let f : Trial G := ⟨g,D,hs,hn,he,fun j => (coord j).closed ht (hD j)
    (Eventually.of_forall fun i => (u i).deriv j)⟩
  exact ⟨f,ht,weak_trace hD hd ht,fun _ _ he' hu => weak_energy hv hD he' hu⟩
end RenewableSelfRevision.Energy
