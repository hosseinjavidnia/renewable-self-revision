import RenewableSelfRevision.Supply.Residues

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {d k : ℕ} {R : ℝ} {f g : ℕ → ℝ}

def comparable (f g : ℕ → ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c*g n ≤ f n ∧ f n ≤ C*g n

def powerBounds (L : ℕ → ℝ) (v : ℝ) (k : ℕ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
    c * (1+(n:ℝ))^k * v^n ≤ L n ∧ L n ≤ C * (1+(n:ℝ))^k * v^n

theorem term_pos (hr : 0 < R) (k n : ℕ) : 0 < comparisonTerm k R n := by
  unfold comparisonTerm
  positivity

theorem residue_test (hd : 0 < d) {L : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    (h : ∀ t, Tendsto (fun n => f (d*n+t) / g (d*n+t)) atTop (𝓝 (L t))) :
    comparable f g ↔ ∀ t < d, 0 < L t := by
  constructor
  · rintro ⟨c,C,hc,_,hu⟩ t _
    refine hc.trans_le (ge_of_tendsto (h t) ?_)
    filter_upwards [(sample_cofinal hd t).eventually hu] with n hn
    exact (le_div_iff₀ (hg _)).mpr hn.1
  intro hl
  obtain ⟨c,hc,hc'⟩ := finite_ratio (fun _ : Fin d => 2) (fun i : Fin d => hl _ i.isLt)
  obtain ⟨C,hC,hC'⟩ := finite_bound (fun i : Fin d => L i.val)
  refine ⟨1/c,C+1,one_div_pos.mpr hc,by positivity,all_late hd fun i => ?_⟩
  have hh : 1/c < L i.val := (div_lt_iff₀' hc).mpr (lt_of_lt_of_le one_lt_two (hc' i))
  have hk : L i.val < C+1 := (hC' i).trans_lt (lt_add_one _)
  filter_upwards [(h i.val).eventually_const_lt hh,(h i.val).eventually_lt_const hk] with n hn hm
  exact ⟨(le_div_iff₀ (hg _)).mp hn.le,(div_le_iff₀ (hg _)).mp hm.le⟩

theorem signed_order (nn : NN K) (hr : 0 < rootprice K ν) :
    comparable (survival K ν) (comparisonTerm (exponent K ν) (rootprice K ν)) ↔
      ∀ t < periodLcm K ν, 0 < residue K ν t :=
  residue_test (lcm_positive nn hr) (term_pos hr _) (residue_limit nn hr)

theorem absolute_order (nn : NN K) (hr : 0 < rootprice K ν) :
    comparable (fun n => |survival K ν n|) (comparisonTerm (exponent K ν) (rootprice K ν)) ↔
      ∀ t < periodLcm K ν, residue K ν t ≠ 0 := by
  simp_rw [←abs_pos]
  apply residue_test (lcm_positive nn hr) (term_pos hr _)
  intro t
  exact (residue_limit nn hr t).abs.congr fun n => by
    rw [quotient,abs_div,abs_of_pos (term_pos hr _ _)]

theorem include_early (hr : 0 < R) (hp : ∀ n, 0 < f n)
    (h : comparable f (comparisonTerm k R)) : powerBounds f R k := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨b,hb,hb'⟩ := finite_ratio (fun i : Fin N => comparisonTerm k R i)
    (fun i : Fin N => hp i.val)
  obtain ⟨a,ha,ha'⟩ := finite_ratio (fun i : Fin N => f i.val)
    (fun i : Fin N => term_pos hr k i.val)
  refine ⟨min c (1/b),max C a,lt_min hc (one_div_pos.mpr hb),hC.trans_le (le_max_left _ _),
    fun n => ?_⟩
  rw [mul_assoc,mul_assoc]
  have hn := (term_pos hr k n).le
  rcases le_or_gt N n with hh|hh
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans (hN n hh).1,
      (hN n hh).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)⟩
  have hu : 1/b * comparisonTerm k R n ≤ f n := by
    rw [one_div,inv_mul_le_iff₀ hb]
    exact hb' ⟨n,hh⟩
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans hu,
    (ha' ⟨n,hh⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)⟩

end RenewableSelfRevision.Supply
