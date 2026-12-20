import RenewableSelfRevision.JointLearning.Hidden

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit RenewableSelfRevision.Predictor
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {n : ℕ} {δ : ℝ}

def loss (W : Window X Y) (v : Y → ℝ) (x : Fin n → Y) :=
  |(∑ k, v (x k))/n - expectation W.marked v|

theorem joint_reports (W : Window X Y) (hw : 0 < W.entry)
    (v : I → Y → ℝ) (hv : ∀ i j, |v i j| ≤ 1) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1) :
    1-Fintype.card I*δ ≤
      ∑ y : Fin n → Y, if ∀ i, loss W (v i) y ≤ radius δ n then
        ∏ k, W.marked (y k) else 0 := by
  let D (i : I) : Device := ⟨Y,‹_›,W.marked,v i,W.marked_law hw,hv i⟩
  let P (y : Fin n → Y) := ∏ k, W.marked (y k)
  let A (i : I) (y : Fin n → Y) := loss W (v i) y ≤ radius δ n
  let V (i : I) (y : Fin n → Y) := if A i y then P y else 0
  have hp : Law P := (Device.normalized ⟨Y,inferInstanceAs (Fintype Y),W.marked,fun _ => 0,W.marked_law hw,
    fun _ => by norm_num⟩ n)
  have he (i : I) : ∑ y, (P y-V i y) ≤ δ := by
    have hh : 1-δ/((n:ℝ)*(n+1)) ≤ ∑ y,V i y := (D i).coverage hn ha
    have hz : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [sum_sub_distrib,hp.sum]
    linarith [div_le_self ha.1.le (by nlinarith : 1 ≤ (n:ℝ)*(n+1))]
  have hh (y : Fin n → Y) :
      P y - (∑ i, (P y - V i y)) ≤ if ∀ i, A i y then P y else 0 := by
    have hx (i : I) : 0 ≤ P y - V i y := by unfold V;split <;> simp [hp.nn]
    split
    · exact sub_le_self _ (sum_nonneg fun i _ => hx i)
    rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hi' := single_le_sum (f:=fun i => P y - V i y) (fun i _ => hx i) (mem_univ i)
    apply sub_nonpos.mpr
    simpa only [V,if_neg hi,sub_zero] using hi'
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun y _ => hh y))
  rw [sum_sub_distrib,hp.sum,sum_comm]
  exact sub_le_sub_left (by simpa using sum_le_sum (s:=univ) (fun i _ => he i)) _

theorem realised_together (W : Window X Y) (hw : 0 < W.entry)
    (v : I → Y → ℝ) (hv : ∀ i j, |v i j| ≤ 1) (hn : 0 < n) (ha : δ ∈ Ioc (0:ℝ) 1)
    (he : Fintype.card I*δ < 1) :
    ∃ x : Fin n → X, 0 < ∏ k, W.density (x k) ∧ (∀ k, W.enters (x k)) ∧
      ∀ i, loss W (v i) (W.report ∘ x) ≤ radius δ n := by
  have hh : ∃ y : Fin n → Y, 0 <
      (if ∀ i, loss W (v i) y ≤ radius δ n then ∏ k, W.marked (y k) else 0) := by
    by_contra! h
    exact (sub_pos.mpr he).not_ge ((joint_reports W hw v hv hn ha).trans
      (sum_nonpos (fun y _ => h y)))
  obtain ⟨y,hy⟩ := hh
  split at hy
  · rename_i h
    obtain ⟨x,hx,hx'⟩ := W.realised y hy hw
    refine ⟨x,hx',fun k => (hx k).1,?_⟩
    rwa [show W.report ∘ x = y from funext (fun k => (hx k).2)]
  exact (lt_irrefl _ hy).elim

end RenewableSelfRevision.JointLearning

