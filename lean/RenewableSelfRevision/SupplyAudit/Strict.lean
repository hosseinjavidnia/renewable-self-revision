import RenewableSelfRevision.SupplyAudit.Resum

noncomputable section
namespace RenewableSelfRevision.Supply
open Matrix Finset Sparse Filter Topology
open scoped Classical
variable {S T : Type*} [Fintype S] [Fintype T]

theorem test_open {α : Type*} {l : Filter α} {A : α → Matrix T T ℝ}
    {K : Matrix T T ℝ} (hn : ∀ᶠ t in l, NN (A t))
    (ha : Tendsto A l (𝓝 K)) (hk : NN K) (hr : 1 < rho K) :
    ∀ᶠ t in l, 1 < rho (A t) := by
  obtain ⟨v,hv,hp,he⟩ := minorant hk (one_pos.trans hr)
  obtain ⟨r,h1,h2⟩ := exists_between hr
  have hh (i : T) : ∀ᶠ t in l, r*v i ≤ (A t *ᵥ v) i := by
    rcases (show 0 ≤ v i from hv i).eq_or_lt with hz|ho
    · filter_upwards [hn] with t ht
      rw [←hz,mul_zero]
      exact vec_nn ht hv i
    have hc : Continuous (fun B : Matrix T T ℝ => (B *ᵥ v) i) := by
      simp only [mulVec,dotProduct]
      fun_prop
    have hlt : r*v i < (K *ᵥ v) i := (mul_lt_mul_of_pos_right h2 ho).trans_le (he i)
    exact (hc.continuousAt.tendsto.comp ha).eventually (le_mem_nhds hlt)
  filter_upwards [eventually_all.mpr hh,hn] with t ht hu
  exact h1.trans_le (sub hu hp ht)

namespace Reset
variable (R : Reset S T)

theorem shift_price {n : ℕ} (h : 1 < rho (R.poly n)) :
    ∃ z : ℝ, ∃ hz : 0 < z, z < 1 ∧ 1 < rho ((R.price z hz.le).poly n) := by
  let f (z : ℝ) := ∑ k ∈ range n, z^(k+1) • R.first k
  have hf (z) (hz : 0 ≤ z) : f z = (R.price z hz).poly n :=
    (R.polynomial z hz n).symm
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 1 = R.poly n := by
    rw [hf 1 zero_le_one]
    congr 1
    simp [price]
  have ht : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (R.poly n)) := he ▸
    hc.continuousWithinAt.tendsto (x:=1) (s:=Set.Iio 1)
  have hu : ∀ᶠ z : ℝ in 𝓝[<] 1, 0 < z := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  have hn : ∀ᶠ z : ℝ in 𝓝[<] 1, NN (f z) := by
    filter_upwards [hu] with z hz
    rw [hf z hz.le]
    exact (R.price z hz.le).poly_nn n
  obtain ⟨z,hz,hz',hh⟩ := (hu.and ((show ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 from
    self_mem_nhdsWithin).and (test_open hn ht (R.poly_nn n) h))).exists
  exact ⟨z,hz,hz',by rwa [←hf]⟩

theorem poly_strict {n : ℕ} (h : 1 < rho (R.poly n)) : 1 < rho R.matrix := by
  obtain ⟨z,hz,hl,hh⟩ := R.shift_price h
  have ht := (R.price z hz.le).below hh
  rw [(R.priced z hz.le).1] at ht
  by_contra! hle
  exact hl.not_ge (ht.trans (mul_le_of_le_one_right hz.le hle))

theorem strict_iff (hr : rho R.N < 1) :
    1 < rho R.matrix ↔ 1 < rho R.series := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := R.above hr h
    exact hn.trans_le (monotone (R.poly_nn n) (R.lower_poly hr n))
  intro h
  obtain ⟨n,hn⟩ := (test_open (Eventually.of_forall R.poly_nn)
    (R.poly_limit hr) (R.series_nn hr) h).exists
  exact R.poly_strict hn

end Reset
end RenewableSelfRevision.Supply
