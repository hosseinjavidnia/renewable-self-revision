import RenewableSelfRevision.Supply.Cover
import RenewableSelfRevision.Perron.Factor

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology Real
open scoped Classical
variable {X W : Type} {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
  {u : S → ℝ} {a r : ℝ} {n : ℕ}

theorem roots (nn : NN K) (hn : 0 ≤ u) :
    Tendsto (fun n : ℕ => survival K u n ^ (1/(n:ℝ))) atTop (𝓝 (peak K u)) := by
  rcases (peak_nn K u).eq_or_lt with hz|hh
  · rw [←hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Fintype.card S),eventually_gt_atTop 0] with n hc hp
    rw [zero_peak nn hn hz.symm n hc,zero_rpow (by positivity)]
  have he := (growth nn hn hh).rexp
  rw [exp_log hh] at he
  refine he.congr fun n => ?_
  rw [rpow_def_of_pos (survives nn hn hh _),mul_one_div]

theorem factor (nn : NN K) (hn : 0 ≤ u) :
    Perron.Block.factor (survival K u) = peak K u := (roots nn hn).limsup_eq

theorem root_iff (hr : 0 ≤ r) (ha : 0 ≤ a) (hn : 0 < n) :
    r < a ^ (1/(n:ℝ)) ↔ r^n < a := by
  rw [← pow_lt_pow_iff_left₀ hr (rpow_nonneg ha _) hn.ne',one_div,
    rpow_inv_natCast_pow ha hn.ne']

namespace Design
variable [Preorder X] [Fintype W] (D : Design X W) {p : W → ℝ}

def lossless (p : W → ℝ) := sSup (Set.range (D.rate p))
def values (p : W → ℝ) : Set ℝ :=
  insert 0 {a | ∃ x n, D.covered x ∧ 0 < n ∧ a = D.tours p n x ^ (1/(n:ℝ))}

theorem computed (hp : ∀ w, 0 < p w) (B : ℕ) :
    Perron.Block.factor (survival (D.matrix p B) (D.bin B).μ) = D.rate p B :=
  factor (kernel_nn hp _) (D.bin B).nn

theorem rate_bound (hp : ∀ w, 0 < p w) (B : ℕ) : D.rate p B ≤ ∑ w, p w := by
  refine upper (v:=1) (kernel_nn hp _) (fun _ => one_pos)
    (sum_nonneg fun w _ => (hp w).le) ?_
  intro i _
  rw [matrix,kernel_value,Pi.one_apply,mul_one]
  refine sum_le_sum fun w _ => ?_
  cases (D.bin B).move i w <;> simp [value,(hp _).le]

theorem bounded (hp : ∀ w, 0 < p w) :
    BddAbove (Set.range (D.rate p)) := ⟨_,Set.forall_mem_range.mpr (D.rate_bound hp)⟩

theorem value_iff (hp : ∀ w, 0 < p w) (hr : 0 ≤ r) :
    (∃ a ∈ D.values p, r < a) ↔ ∃ B, r < D.rate p B := by
  rw [D.cover hp hr]
  constructor
  · rintro ⟨a,(rfl|⟨x,n,hx,hn,rfl⟩),hh⟩
    · exact absurd hh hr.not_gt
    exact ⟨x,n,hx,hn,(root_iff hr (expand_nonneg hp (test_nonneg _) _ _) hn).mp hh⟩
  rintro ⟨x,n,hx,hn,hh⟩
  exact ⟨_,Or.inr ⟨x,n,hx,hn,rfl⟩,(root_iff hr
    (expand_nonneg hp (test_nonneg _) _ _) hn).mpr hh⟩

theorem equality (hp : ∀ w, 0 < p w) : D.lossless p = sSup (D.values p) := by
  have hn : 0 ≤ D.lossless p :=
    (peak_nn _ _).trans (le_csSup (D.bounded hp) (Set.mem_range_self 0))
  have hu : ∀ a ∈ D.values p, a ≤ D.lossless p := by
    intro a ha
    by_contra! h
    obtain ⟨B,hB⟩ := (D.value_iff hp hn).mp ⟨a,ha,h⟩
    exact hB.not_ge (le_csSup (D.bounded hp) (Set.mem_range_self _))
  have he : BddAbove (D.values p) := ⟨_,fun _ ha => hu _ ha⟩
  have hz : (0:ℝ) ∈ D.values p := Or.inl rfl
  refine le_antisymm ?_ (csSup_le ⟨0,hz⟩ hu)
  apply csSup_le (Set.range_nonempty _)
  rintro a ⟨B,rfl⟩
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := (D.value_iff hp (le_csSup he hz)).mpr ⟨B,h⟩
  exact hb'.not_ge (le_csSup he hb)

end Design
end RenewableSelfRevision.Supply
