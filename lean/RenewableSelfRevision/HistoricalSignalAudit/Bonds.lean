import RenewableSelfRevision.Predictor.Poisson
import RenewableSelfRevision.Sparse.Powers

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Bonds
open Predictor Filter Topology Finset Relation
open scoped Classical Matrix Matrix.Norms.Operator

variable {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} {a t : ℝ} {m : ℕ}

theorem connected (K : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (h : ∀ i j : Fin (m+1),i.val+1=j.val → 0 < K i j ∧ 0 < K j i)
    (i j : Fin (m+1)) : Sparse.reach K i j := by
  have he (n : ℕ) (hn : n < m+1) :
      Sparse.reach K 0 ⟨n,hn⟩ ∧ Sparse.reach K ⟨n,hn⟩ 0 := by
    induction n with
    | zero => exact ⟨.refl,.refl⟩
    | succ n ih =>
      have hl : n < m+1 := by omega
      obtain ⟨hu,hd⟩ := h ⟨n,hl⟩ ⟨n+1,hn⟩ rfl
      exact ⟨(ih hl).1.tail hu, .head hd (ih hl).2⟩
  exact (he _ i.isLt).2.trans (he _ j.isLt).1

theorem positive (ha : 0 < a) (ht : 0 < t)
    (hp : Subkernel (Step Q a)) (i j : S) (h : Sparse.reach (Step Q a) i j) :
    0 < flow Q t i j := by
  obtain ⟨k,hk⟩ := Sparse.reach_pos hp.nn h
  have he : Continuous (fun A : Matrix S S ℝ => A i j) := by fun_prop
  have hp' : 0 < poisson (a*t) k := by unfold poisson;positivity
  refine lt_of_lt_of_le (mul_pos hp' hk) ?_
  apply ge_of_tendsto ((he.tendsto _).comp (uniformization Q ha t).tendsto_sum_nat)
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Function.comp_apply,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact single_le_sum (f:=fun r => poisson (a*t) r*(Step Q a ^ r) i j)
    (fun r _ => mul_nonneg (poisson_nn (mul_pos ha ht).le r) ((hp.pow r).nn _ _))
    (mem_range.mpr hn)

theorem minimum (K : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hk : Killed K) (h : ∀ i j : Fin (m+1),i.val+1=j.val → 0 < K i j ∧ 0 < K j i)
    (ht : 0 < t) :
    ∃ c : ℝ,0 < c ∧ IsLeast (Set.range fun z : Fin (m+1) × Fin (m+1) => flow K t z.1 z.2) c := by
  let d := ‖K‖+1
  have hd : 0 < d := by unfold d;positivity
  have hp := hk.uniform hd (fun i => (diagonal_le K i).trans (lt_add_one _).le)
  have he (i j : Fin (m+1)) (hij : i.val+1=j.val) :
      0 < Step K d i j ∧ 0 < Step K d j i := by
    have hh : i ≠ j := by intro hh;subst j;omega
    simp only [Step,Matrix.add_apply,Matrix.one_apply,if_neg hh,if_neg hh.symm,zero_add,
      Matrix.smul_apply,smul_eq_mul]
    exact ⟨mul_pos (inv_pos.mpr hd) (h _ _ hij).1,mul_pos (inv_pos.mpr hd) (h _ _ hij).2⟩
  obtain ⟨⟨i,j⟩,_,hl⟩ := univ.exists_min_image
    (fun z : Fin (m+1) × Fin (m+1) => flow K t z.1 z.2) univ_nonempty
  refine ⟨_,positive hd ht hp i j (connected _ he _ _),⟨(i,j),rfl⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact hl _ (mem_univ z)

end RenewableSelfRevision.HistoricalSignalAudit.Bonds
