import RenewableSelfRevision.Commit.Sketch
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

def bump (c : ℝ) : ContDiffBump c := ⟨1/2,1,by norm_num,by norm_num⟩
def node (c : ℝ) : ℝ → ℝ := bump c

theorem compact (c : ℝ) :
    HasCompactSupport (node c) ∧ tsupport (node c) = Metric.closedBall c 1 ∧
    ∀ n : ℕ, ContDiff ℝ n (node c) :=
  ⟨(bump c).hasCompactSupport,(bump c).tsupport_eq,fun _ => (bump c).contDiff⟩

@[simp] theorem center (c : ℝ) : node c c = 1 :=
  (bump c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump c).rIn_pos.le)

theorem remote {c z : ℝ} (h : 1 ≤ dist z c) : node c z = 0 :=
  (bump c).zero_of_le_dist h

theorem disjoint {x y : ℝ} (h : 4 < dist x y) :
    Disjoint (tsupport (node x)) (tsupport (node y)) := by
  rw [(compact x).2.1,(compact y).2.1,Set.disjoint_left]
  intro z hz hy
  rw [Metric.mem_closedBall,dist_comm] at hz
  rw [Metric.mem_closedBall] at hy
  linarith [dist_triangle x z y]

variable {I : Type*} [Fintype I]

def code (i : I) := (5:ℝ) * ((Fintype.equivFin I i).val:ℝ)

theorem spaced {i j : I} (h : i ≠ j) : 4 < dist (code i) (code j) := by
  have hn : (Fintype.equivFin I i).val ≠ (Fintype.equivFin I j).val :=
    fun e => h ((Fintype.equivFin I).injective (Fin.ext e))
  rw [Real.dist_eq]
  unfold code
  rcases Nat.lt_or_gt_of_ne hn with hl|hg
  · have hh := (Nat.cast_le (α:=ℝ)).mpr (Nat.succ_le_of_lt hl)
    rw [Nat.cast_succ] at hh
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hh := (Nat.cast_le (α:=ℝ)).mpr (Nat.succ_le_of_lt hg)
  rw [Nat.cast_succ] at hh
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

def bank (f : I → V) (x : ℝ) := ∑ i, node (code i) x • f i

theorem cardinal (f : I → V) (j : I) : bank f (code j) = f j := by
  rw [bank, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    rw [remote (by linarith [spaced (Ne.symm h)] : 1 ≤ dist (code j) (code i)),zero_smul]
  simp

theorem guard (f : I → V) {z : ℝ} (h : ∀ i : I, 1 ≤ dist z (code i)) : bank f z = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [remote (h i),zero_smul]

theorem endpoints (p c a : ℝ) (hp : 4 < dist p c) (ha : 4 < dist a p) (hb : 4 < dist a c)
    (x u v d₀ d : V) (hu : u false = 0) (hd : d false = 0) :
    let S := residual (node p) (node c) u v
    let T := residual (node p) (node c) (u-d) (v+d₀-d)
    let T' := residual (node p) (node c) (u-d) (0:V)
    x+d+T c = x+d₀+S c ∧ x+d+T p = x+S p ∧ x+d+T a = x+d ∧
    (x+d+T p) false = (x+d) false ∧
    (∀ z, 1 ≤ dist z p → 1 ≤ dist z c → T z = 0 ∧ S z = 0) ∧
    (∀ z, 1 ≤ dist z c → T' z = T z) := by
  have hp' := remote (by linarith : 1 ≤ dist p c)
  have hc' := remote (by rw [dist_comm];linarith : 1 ≤ dist c p)
  obtain ⟨h1,h2,h3⟩ := deployed (node p) (node c) p c (center _) hc' hp' (center _) x u v d₀ d
  refine ⟨h1,h2,?_,?_,fun z hz hw => h3 z (remote hz) (remote hw),
    fun z hz => paid_cleanup _ _ _ _ _ (remote hz)⟩
  · rw [(h3 a (remote (by linarith)) (remote (by linarith))).1,add_zero]
  · simp [Learning.residual,hp',hu,hd]

end RenewableSelfRevision.Commit
