import RenewableSelfRevision.Markov.Stationary
import Mathlib.Analysis.Convex.StdSimplex

/-!
A finite weighted directed graph, allowing parallel edges and padding by
zero weights. Nonempty rows exclude the isolated zero singleton.
The Perron vector is derived by maximising a subeigenvalue over a
compact simplex. Strict slack would propagate along every reversed
path and contradict maximality.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron
open Finset Filter
open scoped Topology

structure Block (S A : Type*) [Fintype A] where
  dest : S → A → S
  p : S → A → ℝ
  nn : ∀ i a, 0 ≤ p i a
  live : ∀ i, ∃ a, 0 < p i a
  reach : ∀ i j, Relation.ReflTransGen (fun x y => ∃ a, 0 < p x a ∧ dest x a = y) i j

namespace Block
variable {S A : Type*} [Fintype A] (P : Block S A)

def op : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x i := ∑ a, P.p i a * x (P.dest i a)
  map_add' x y := by
    funext i
    simp [mul_add, sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [mul_sum, mul_left_comm]

theorem op_apply (x : S → ℝ) (i : S) :
    P.op x i = ∑ a, P.p i a * x (P.dest i a) := rfl

theorem op_mono {x y : S → ℝ} (h : x ≤ y) : P.op x ≤ P.op y :=
  fun i => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h (P.dest i a)) (P.nn i a)

theorem op_nn {x : S → ℝ} (h : 0 ≤ x) : 0 ≤ P.op x :=
  (map_zero P.op).symm.le.trans (P.op_mono h)

theorem op_edge {x : S → ℝ} (h : 0 ≤ x) (i : S) (a : A)
    (hp : 0 < P.p i a) (hx : 0 < x (P.dest i a)) : 0 < P.op x i :=
  lt_of_lt_of_le (mul_pos hp hx) (single_le_sum
    (f := fun b => P.p i b * x (P.dest i b))
    (fun b _ => mul_nonneg (P.nn i b) (h (P.dest i b))) (mem_univ a))

theorem op_one_pos (i : S) : 0 < P.op 1 i := by
  obtain ⟨a,ha⟩ := P.live i
  exact P.op_edge (fun _ => zero_le_one) i a ha zero_lt_one

def slack (r : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) := P.op - r • LinearMap.id

theorem slack_apply (r : ℝ) (x : S → ℝ) (i : S) :
    P.slack r x i = P.op x i - r * x i := rfl

theorem slack_op (r : ℝ) (x : S → ℝ) : P.slack r (P.op x) = P.op (P.slack r x) := by
  simp [slack]

theorem transfer_slack {r : ℝ} {x : S → ℝ} (hx : 0 ≤ x)
    (h : 0 ≤ P.slack r x) {j : S} (hj : 0 < P.slack r x j) (i : S) :
    ∃ y : S → ℝ, 0 ≤ y ∧ 0 ≤ P.slack r y ∧ 0 < P.slack r y i := by
  induction P.reach i j generalizing x with
  | refl => exact ⟨x,hx,h,hj⟩
  | @tail a b _ hab ih =>
    obtain ⟨k,hk,rfl⟩ := hab
    exact ih (x := P.op x) (P.op_nn hx) (by rw [P.slack_op]; exact P.op_nn h)
      (by rw [P.slack_op]; exact P.op_edge h a k hk hj)

variable [Fintype S]

theorem all_slack {r : ℝ} {x : S → ℝ} (hx : 0 ≤ x)
    (h : 0 ≤ P.slack r x) {j : S} (hj : 0 < P.slack r x j) :
    ∃ y : S → ℝ, 0 ≤ y ∧ ∀ i, 0 < P.slack r y i := by
  choose v hv hs hp using P.transfer_slack hx h hj
  refine ⟨∑ i, v i, sum_nonneg (fun i _ => hv i), ?_⟩
  intro i
  rw [map_sum, sum_apply]
  exact lt_of_lt_of_le (hp i) (single_le_sum
    (f := fun j => P.slack r (v j) i) (fun j _ => hs j i) (mem_univ i))

variable [Nonempty S]

theorem sub_bound {r : ℝ} {x : S → ℝ} (hpos : ∃ j, 0 < x j)
    (h : 0 ≤ P.slack r x) : r ≤ ∑ j, P.op 1 j := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨j,hj⟩ := hpos
  have ht := hj.trans_le (hi j (mem_univ j))
  have hs : P.op x i ≤ x i * P.op 1 i := by
    have hu := P.op_mono (y := x i • (1 : S → ℝ))
      (show x ≤ _ from fun k => by simpa using hi k (mem_univ k)) i
    simpa [map_smul] using hu
  have hr : r * x i ≤ P.op x i := sub_nonneg.mp (h i)
  apply le_trans _ (single_le_sum (f := P.op 1) (fun k _ => (P.op_one_pos k).le) (mem_univ i))
  exact (mul_le_mul_iff_left₀ ht).mp (by rw [mul_comm (P.op 1 i)]; exact hr.trans hs)

theorem extremal :
    ∃ (r : ℝ) (x : S → ℝ), 0 ≤ r ∧ x ∈ stdSimplex ℝ S ∧ 0 ≤ P.slack r x ∧
      ∀ (t : ℝ) (y : S → ℝ), 0 ≤ y → (∃ i, 0 < y i) → 0 ≤ P.slack t y → t ≤ r := by
  classical
  let B := ∑ j, P.op 1 j
  let K := (Set.Icc (0:ℝ) B ×ˢ stdSimplex ℝ S) ∩
    {z : ℝ × (S → ℝ) | 0 ≤ P.slack z.1 z.2}
  have closed : IsClosed {z : ℝ × (S → ℝ) | 0 ≤ P.slack z.1 z.2} := by
    change IsClosed {z : ℝ × (S → ℝ) | ∀ i, 0 ≤ P.slack z.1 z.2 i}
    rw [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    simp only [slack_apply, op_apply]
    fun_prop
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_stdSimplex S)).inter_right closed
  obtain ⟨o⟩ := ‹Nonempty S›
  have hxo := single_mem_stdSimplex ℝ o
  have hne : K.Nonempty := by
    refine ⟨(0,Pi.single o 1), ⟨⟨le_rfl, sum_nonneg (fun i _ => (P.op_one_pos i).le)⟩,hxo⟩, ?_⟩
    intro i
    simpa [slack_apply] using P.op_nn hxo.1 i
  obtain ⟨⟨r,x⟩,⟨⟨⟨hr,_⟩,hx⟩,hs⟩,hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  refine ⟨r,x,hr,hx,hs,?_⟩
  intro t y hy hpos ht
  rcases le_total t 0 with ht0 | ht0
  · exact ht0.trans hr
  let c := ∑ j, y j
  obtain ⟨j,hj⟩ := hpos
  have hc : 0 < c := lt_of_lt_of_le hj (single_le_sum (f := y) (fun i _ => hy i) (mem_univ j))
  apply hmax (a := (t,c⁻¹ • y))
  refine ⟨⟨⟨ht0,P.sub_bound ⟨j,hj⟩ ht⟩,?_,?_⟩,?_⟩
  · exact fun i => mul_nonneg (inv_nonneg.mpr hc.le) (hy i)
  · change (∑ i, c⁻¹ * y i) = 1
    rw [← mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  · change 0 ≤ P.slack t (c⁻¹ • y)
    rw [map_smul]
    exact fun i => mul_nonneg (inv_nonneg.mpr hc.le) (ht i)

theorem impossible_strict {r : ℝ}
    (hmax : ∀ (t : ℝ) (y : S → ℝ), 0 ≤ y → (∃ i, 0 < y i) → 0 ≤ P.slack t y → t ≤ r)
    {x : S → ℝ} (hx : 0 ≤ x) (hs : ∀ i, 0 < P.slack r x i) : False := by
  have hp : ∃ i, 0 < x i := by
    by_contra! h
    have hz : x = 0 := le_antisymm h hx
    obtain ⟨i⟩ := ‹Nonempty S›
    simpa [hz] using hs i
  have h : ∀ᶠ t in 𝓝[>] r, ∀ i, 0 < P.slack t x i := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous fun t => P.slack t x i := by
      simp only [slack_apply]
      fun_prop
    exact (hcont.continuousWithinAt (x := r)).eventually (lt_mem_nhds (hs i))
  obtain ⟨t,ht,ht'⟩ := (h.and self_mem_nhdsWithin).exists
  exact not_lt_of_ge (hmax t x hx hp (fun i => (ht i).le)) ht'

structure Eigen where
  root : ℝ
  v : S → ℝ
  pos : 0 < root
  positive : ∀ i, 0 < v i
  row : ∀ i, P.op v i = root * v i

theorem exists_eigen : Nonempty P.Eigen := by
  obtain ⟨r,x,hr,hx,hs,hmax⟩ := P.extremal
  have he (j : S) : P.op x j = r * x j := by
    have ht : 0 ≤ P.slack r x j := hs j
    rcases ht.eq_or_lt with hz | hp
    · exact sub_eq_zero.mp hz.symm
    obtain ⟨y,hy,hy'⟩ := P.all_slack hx.1 hs hp
    exact False.elim (P.impossible_strict hmax hy hy')
  have hp : 0 < r := by
    refine hr.lt_of_ne fun hz => ?_
    apply P.impossible_strict hmax (x := 1) (fun _ => zero_le_one)
    intro i
    simpa [slack_apply, ← hz] using P.op_one_pos i
  refine ⟨⟨r,x,hp,?_,he⟩⟩
  intro i
  refine (hx.1 i).lt_of_ne fun hi => ?_
  have hz (j : S) : x j = 0 := by
    induction P.reach i j with
    | refl => exact hi.symm
    | @tail a b _ hab ih =>
      obtain ⟨k,hk,rfl⟩ := hab
      by_contra h
      have hh := P.op_edge hx.1 a k hk (lt_of_le_of_ne (hx.1 _) (Ne.symm h))
      rw [he, ih, mul_zero] at hh
      exact lt_irrefl _ hh
  have hz' := hx.2
  simp [hz] at hz'

def eigen : P.Eigen := Classical.choice P.exists_eigen
end Block
end RenewableSelfRevision.Perron
