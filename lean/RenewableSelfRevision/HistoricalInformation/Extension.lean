import RenewableSelfRevision.HistoricalInformation.Comparison
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set Metric
variable {X Y E Z : Type*} [PseudoMetricSpace X] [MetricSpace Y] [MetricSpace E] [MetricSpace Z]
    {A : Set X} {F G : X → Y} {L ε : ℝ}

theorem equalizer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {A : Set X} {f g : X → Y} (hA : Dense A) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ A, f x = g x) : f=g :=
  funext fun x => Set.EqOn.closure (fun _ hx => h _ hx) hf hg (hA x)

theorem extend [CompleteSpace Y] (hA : Dense A) (f : A → Y) (hf : UniformContinuous f) :
    ∃! g : X → Y, Continuous g ∧ ∀ x : A, g x = f x := by
  refine ⟨hA.extend f,⟨(hA.uniformContinuous_extend hf).continuous,hA.extend_of_ind hf⟩,?_⟩
  rintro h ⟨hc,he⟩
  exact equalizer hA hc (hA.uniformContinuous_extend hf).continuous
    (fun x hx => (he ⟨x,hx⟩).trans (hA.extend_of_ind hf ⟨x,hx⟩).symm)

theorem transformed (hA : Dense A) (hF : Continuous F)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ A, ∀ y ∈ A,dist (F x) (F y) = f (dist x y)) :
    ∀ x y, dist (F x) (F y) = f (dist x y) := by
  have ha (x) (hx : x ∈ A) := equalizer hA
    (continuous_const.dist hF : Continuous (fun y => dist (F x) (F y)))
    (hf.comp (continuous_const.dist continuous_id)) (h x hx)
  intro x y
  exact congrFun (equalizer hA
    (hF.dist continuous_const : Continuous (fun z => dist (F z) (F y)))
    (hf.comp (continuous_id.dist continuous_const))
    (fun z hz => congrFun (ha z hz) y)) x

theorem affect_dense (hA : Dense A) (hF : Continuous F)
    {f : Y → E} {g : Z → E} {w : X → Z}
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (h : ∀ x ∈ A, f (F x) = g (w x)) : ∀ x, f (F x) = g (w x) :=
  congrFun (equalizer hA (hf.comp hF) (hg.comp hw) h)

def bounded (L : ℝ) (F : X → Y) := ∀ x y, dist (F x) (F y) ≤ L*dist x y

theorem near (hL : 0 ≤ L) (hA : A.Nonempty)
    (hF : bounded L F) (hG : bounded L G) (hh : EqOn F G A) (x : X) :
    dist (F x) (G x) ≤ 2*L*infDist x A := by
  have ha (a) (ha : a ∈ A) : dist (F x) (G x) ≤ 2*L*dist x a := by
    have hu := dist_triangle (F x) (F a) (G x)
    rw [hh ha,dist_comm (G a)] at hu
    have hf := hF x a
    rw [hh ha] at hf
    linarith [hG x a]
  rcases hL.eq_or_lt with h|h
  · obtain ⟨a,h'⟩ := hA
    simpa [←h] using ha a h'
  rw [←div_le_iff₀' (by positivity : 0 < 2*L),le_infDist hA]
  exact fun a h' => (div_le_iff₀' (by positivity)).mpr (ha a h')

theorem midpoint_obstruction :
    ¬ ∃ x ∈ ({0,1} : Set ℝ), dist 0 x ≤ 1/2 ∧ dist 1 x ≤ 1/2 := by
  rintro ⟨x,hx,hh⟩
  simp at hx
  rcases hx with rfl|rfl <;>norm_num [Real.dist_eq] at hh

theorem falsifier (hF : bounded L F) {a b : X} {y z : Y}
    (ha : dist y (F a) ≤ ε) (hb : dist z (F b) ≤ ε) :
    dist y z ≤ L*dist a b+2*ε ∧ max 0 (dist y z-L*dist a b)/2 ≤ ε := by
  have hh : dist y z ≤ L*dist a b+2*ε := by
    rw [dist_comm z] at hb
    linarith [dist_triangle y (F a) z,dist_triangle (F a) (F b) z,hF a b]
  exact ⟨hh,(div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (max_le (by linarith [dist_nonneg (x:=y) (y:=F a)]) (by linarith))⟩

theorem fixed {x y : X} (h : Continuous F) (he : dist x y = 0)
    (σ : Y → Y) (hy : F y = σ (F x)) : σ (F x) = F x := by
  rw [←hy]
  exact ((inseparable_iff.mpr he).map h).eq.symm

end RenewableSelfRevision.HistoricalInformation
