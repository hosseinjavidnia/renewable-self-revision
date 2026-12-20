import RenewableSelfRevision.Airy.Asymptotic

/-! Exact optimization of the leading cubic polynomial in the spatial
scale. The compact price remainder is bounded independently of slack. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

def coefficient (ℓ c : ℝ) := 2*c^3*ℓ^2/27

def cost (ℓ a s : ℝ) := -Leak.optimum ℓ a (ℓ*(1-a)+s)

variable {ℓ z a c k s : ℝ} (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c)

theorem identity (ℓ a s z : ℝ) :
    -Leak.shifted ℓ a (ℓ*(1-a)+s) z = excess ℓ a z - z*s := by
  unfold excess Leak.shifted
  ring

include hl hc in
theorem cubic (hk : k^3 = 2*ℓ*z) (hp : 0 ≤ k) (hs : 0 < s) :
    s^2*(k^2*c/2 - z*s) ≤ coefficient ℓ c := by
  have he : 0 ≤ (3*s*k-2*ℓ*c)^2 * (3*s*k+ℓ*c) := by positivity
  apply le_of_mul_le_mul_left _ hl
  unfold coefficient
  linarith [congrArg (fun y => s^3*y) hk]

theorem cubic_eq (ℓ c : ℝ) (hs : 0 < s) (hℓ : 0 < ℓ) :
    let k := 2*ℓ*c/(3*s)
    s^2*(k^2*c/2 - k^3/(2*ℓ)*s) = coefficient ℓ c := by
  dsimp only [coefficient]
  field_simp
  ring

include hl ha ha' hc

theorem lower_cost (hc' : c < a₁) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), coefficient ℓ c - s^2*(ℓ+1) ≤ s^2*cost ℓ a s := by
  have ht : Tendsto (fun s => 2*ℓ*c/(3*s)) (𝓝[>] (0:ℝ)) atTop := by
    refine Tendsto.congr' ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show 0 < 2*ℓ*c/3 by positivity))
    exact Eventually.of_forall fun s => by ring
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually (below hl ha ha' hc hc')] with s hs h
  change 0 < s at hs
  let k := 2*ℓ*c/(3*s)
  let z := k^3/(2*ℓ)
  have he : k^3 = 2*ℓ*z := by unfold z; field_simp
  have hz : 0 ≤ z := by unfold z k; positivity
  have hu := (Leak.minimum hl ha (lt_add_of_pos_right (ℓ*(1-a)) hs)).2 z hz
  have hh : excess ℓ a z - z*s ≤ cost ℓ a s := by rw [← identity]; exact neg_le_neg hu
  have hh' : k^2*c/2 - (ℓ+1) ≤ excess ℓ a z := h z he
  have hq : s^2*(k^2*c/2-z*s) = coefficient ℓ c := cubic_eq ℓ c hs hl
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg s)]

theorem global_upper (hn : ai (-c) < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ≥ 0, excess ℓ a z ≤ scale ℓ z ^2*c/2 + C := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((scale_limit hl).eventually (above hl ha ha' hc hn))
  have he : Continuous (excess ℓ a) := (Leak.shifted_continuous hl.le ha _).neg
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=0) (b:=M)).exists_bound_of_continuousOn
    he.continuousOn
  refine ⟨ℓ^2+1+|R|,by positivity,fun z hz => ?_⟩
  rcases le_total M z with h|h
  · exact (hM z h z (scale_cube hl hz)).trans (by linarith [abs_nonneg R])
  have hu := hR z ⟨hz,h⟩
  rw [Real.norm_eq_abs] at hu
  exact (le_abs_self _).trans (hu.trans (by
    linarith [sq_nonneg ℓ,le_abs_self R,mul_nonneg (sq_nonneg (scale ℓ z)) hc.le]))

theorem upper_cost (hn : ai (-c) < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s > 0, s^2*cost ℓ a s ≤ coefficient ℓ c + s^2*C := by
  obtain ⟨C,hC,he⟩ := global_upper hl ha ha' hc hn
  refine ⟨C,hC,fun s hs => ?_⟩
  obtain ⟨z,hz,hz'⟩ := (Leak.minimum hl ha (lt_add_of_pos_right (ℓ*(1-a)) hs)).1
  have hp : 0 ≤ scale ℓ z := by unfold scale; positivity
  rw [cost,←hz',identity]
  linarith [cubic hl hc (scale_cube hl hz) hp hs,mul_le_mul_of_nonneg_left (he z hz) (sq_nonneg s)]

end RenewableSelfRevision.Airy
