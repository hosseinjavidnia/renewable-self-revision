import RenewableSelfRevision.Supply.Counted

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Sparse Filter Topology
open scoped Classical
variable {b u q v r s c C : ℝ} {M h n k : ℕ} {L T : ℕ → ℝ}

theorem served_power (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hv : b < v) (hL : powerBounds L v k) (hM : 0 < M) (hi : h ≤ M) :
    powerBounds (served b u q L M h) (rho (stock b u q v M)) k := by
  let a := rho (stock b u q v M)
  have he : b < a := (stock_gap hb hu hq hv hM).1
  have ha := hb.trans he
  have hv' := hb.trans hv
  obtain ⟨r,hr,hr'⟩ := exists_between he
  obtain ⟨c,C,hc,hC,hsand⟩ := served_comparison hb (Set.Ioo_subset_Icc_self hu)
    (Set.Ioo_subset_Icc_self hq) hv' hr hL
  obtain ⟨x,y,hx,hy,hs⟩ := scalar_power hb hu hq hv' M
  refine include_early ha (served_pos hb hu.1.le hu.2.le hq.1.le hq.2.le (hL.pos hv') _ _)
    ⟨c*(x/2),C*y,by positivity,mul_pos hC hy,?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (hb.trans hr) ha).le ((div_lt_one ha).mpr hr')
  filter_upwards [ht.eventually_lt_const (half_pos hx)] with n hn
  have hn' : r^n < x/2 * a^n := (div_lt_iff₀ (pow_pos ha n)).mp (by rwa [←div_pow])
  obtain ⟨hl,hu'⟩ := hsand M h n
  obtain ⟨hl',hu''⟩ := hs _ hi n
  rw [comparisonTerm]
  constructor
  · have hh : x/2 * a^n ≤ scalar b u q v M h n - r^n := by linarith
    refine le_trans ?_ hl
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hh (by positivity))
  · exact hu'.trans ((mul_le_mul_of_nonneg_left hu'' (by positivity)).trans_eq (by ring))

def exits (b : ℝ) (L : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, L (n-1-j)*b^j

theorem convolution (hb : 0 < b) (hs : b < s) (hr : s ≤ r) (hc : 0 ≤ C)
    (hL : ∀ i, L i ≤ C * (1+(i:ℝ))^k * r^i) (n : ℕ) :
    exits b L n ≤ (C / (s-b)) * (1+(n:ℝ))^k * r^n := by
  have hr' := hb.trans (hs.trans_le hr)
  have hq := div_pos hb hr'
  have hu := (div_lt_one hr').mpr (hs.trans_le hr)
  have ht := hasSum_geometric_of_lt_one hq.le hu
  calc
    _ ≤ (C * (1+(n:ℝ))^k * r^n / r) * ∑ j ∈ range n, (b/r)^j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hh := mem_range.mp hj
      refine (mul_le_mul_of_nonneg_right (hL _) (pow_pos hb j).le).trans ?_
      rw [div_pow,show r^n=r^(n-1-j)*r^j*r by rw [←pow_add,←pow_succ]; congr 1; omega]
      field_simp
      gcongr
      omega
    _ ≤ (C * (1+(n:ℝ))^k * r^n / r) * (1-b/r)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun j _ => (pow_pos hq j).le) ht)
        (by positivity)
    _ = (C / (r-b)) * (1+(n:ℝ))^k * r^n := by field_simp
    _ ≤ _ := by have := sub_pos.mpr hs; gcongr

theorem service_power (hb : 0 < b) (hr : b < r) (hL : powerBounds L r k)
    (hl : ∀ n, L n ≤ T n) (hu : ∀ n, T n ≤ L n + exits b L n) : powerBounds T r k := by
  obtain ⟨c,C,hc,hC,h⟩ := hL
  have hh := sub_pos.mpr hr
  refine ⟨c,C+C/(r-b),hc,by positivity,fun n => ⟨(h n).1.trans (hl n),?_⟩⟩
  rw [add_mul,add_mul]
  exact (hu n).trans (add_le_add (h n).2 (convolution hb hr le_rfl hC.le (fun i => (h i).2) n))

end RenewableSelfRevision.Supply
