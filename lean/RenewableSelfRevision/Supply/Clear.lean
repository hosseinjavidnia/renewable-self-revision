import RenewableSelfRevision.Supply.Rational

noncomputable section
namespace RenewableSelfRevision.Supply
open Module Finset Real Entry Entry.Graph Filter Topology
open scoped Classical
variable {E J : Type*} [Fintype E] {D : Set E} {x y : E → ℝ} {g : E → J → ℤ}

def integralCounts (x : E → ℝ) (N : ℕ) (c : E → ℕ) := 0 < N ∧ ∀ e, (c e:ℝ) = N*x e

theorem clear_denoms (q : E → ℚ) (hq : ∀ e, 0 ≤ (q e:ℝ)) :
    ∃ N c, integralCounts (fun e => (q e:ℝ)) N c := by
  let N := ∏ e, (q e).den
  have hn : 0 < N := prod_pos fun e _ => (q e).den_pos
  have hu (e) : ∃ n : ℕ, (n:ℝ) = N*(q e:ℝ) := by
    obtain ⟨m,hm⟩ := dvd_prod_of_mem (fun e => (q e).den) (mem_univ e)
    have he : N = _ := hm
    have hh := Rat.den_mul_eq_num (q e)
    have hv : 0 ≤ (q e).num := Rat.num_nonneg.mpr (by exact_mod_cast hq e)
    refine ⟨m*(q e).num.toNat,?_⟩
    rw [he,Nat.cast_mul,Nat.cast_mul,
      show ((q e).num.toNat:ℝ)=((q e).num:ℝ) by exact_mod_cast Int.toNat_of_nonneg hv,
      mul_comm _ (m:ℝ),mul_assoc]
    congr 1
    exact_mod_cast hh.symm
  choose c hc using hu
  exact ⟨N,c,hn,hc⟩

theorem mix_in {U : Set (E → ℝ)} (hU : IsOpen U) (hu : x ∈ U)
    (hx : x ∈ feasible (integralData g) D) (hy : y ∈ feasible (integralData g) D)
    (hp : ∀ e ∈ D, 0 < y e) :
    ∃ z ∈ U, z ∈ feasible (integralData g) D ∧ ∀ e ∈ D, 0 < z e := by
  let f (a : ℝ) := (1-a) • x + a • y
  have hf : Continuous f := by unfold f; fun_prop
  have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), f a ∈ U :=
    (hf.continuousWithinAt).eventually (hU.mem_nhds (by simpa [f]))
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have hlt : ∀ᶠ a in 𝓝[>] (0:ℝ), a < 1 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  obtain ⟨a,ha,ha2,hh⟩ := (hpos.and (hlt.and hh)).exists
  refine ⟨_,hh,feasible_mix _ hx hy (sub_nonneg.mpr ha2.le) ha.le (by ring),?_⟩
  exact fun e he => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha2.le) (hx.1.1.1 e))
    (mul_pos ha (hp e he))

theorem integer_approx [Fintype J] {U : Set (E → ℝ)} (hU : IsOpen U) (hu : x ∈ U)
    (hx : x ∈ feasible (integralData g) D) (hy : y ∈ feasible (integralData g) D)
    (hp : ∀ e ∈ D, 0 < y e) :
    ∃ z ∈ U, z ∈ feasible (integralData g) D ∧ (∀ e ∈ D, 0 < z e) ∧ ∃ N c, integralCounts z N c := by
  obtain ⟨w,hw,hf,hp'⟩ := mix_in hU hu hx hy hp
  obtain ⟨f,ht⟩ := rational_maps
  have hh : Tendsto (fun n => prop (f n) w) atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    simpa [prop] using (ht (w e)).div (ht 1) one_ne_zero
  obtain ⟨n,h1,h2,h3⟩ := ((hh.eventually (hU.mem_nhds hw)).and (rational_flow hf ht)).exists
  refine ⟨_,h1,h2,fun e he => h3 e (hp' e he),?_⟩
  exact clear_denoms (fun e => f n (w e)/f n 1) h2.1.1.1

end RenewableSelfRevision.Supply
