import RenewableSelfRevision.Supply.Menu

/-! Exact material equalities survive rational approximation. A single
rational-linear functional acts on all coordinates and is then rescaled. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Module Finset Real Entry Entry.Graph Filter Topology
open scoped Classical

theorem rational_maps :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun n => (f n x:ℝ)) atTop (𝓝 x) := by
  let B := Free.chooseBasis ℚ ℝ
  have hp (x : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n:ℝ)) atTop (𝓝 x) := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose v hv using hu
    exact ⟨v,ht.congr fun n => (hv n).symm⟩
  choose q hq using hp
  let f := fun n => B.constr ℚ (fun i => q (B i) n)
  refine ⟨f,fun x => ?_⟩
  have hx : x ∈ Submodule.span ℚ (Set.range B) := by rw [B.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simpa only [f,Basis.constr_basis] using hq (B i)
  | zero => simp
  | add x y _ _ ih ih' => simpa only [map_add,Rat.cast_add] using ih.add ih'
  | smul a x _ ih =>
    simp only [map_smul]
    simp only [Rat.smul_def,Rat.cast_mul,Rat.cast_id]
    exact ih.const_mul _

theorem rational_nonnegative {f : ℕ → ℝ →ₗ[ℚ] ℚ}
    (hf : ∀ x : ℝ, Tendsto (fun n => (f n x:ℝ)) atTop (𝓝 x))
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ n in atTop, 0 ≤ (f n x:ℝ) := by
  rcases hx.eq_or_lt with h|h
  · simp [←h]
  exact ((hf _).eventually_const_lt h).mono fun _ hh => hh.le

variable {E J : Type*} [Fintype E] {D : Set E} {x : E → ℝ}
def integralData (g : E → J → ℤ) := fun e j => (g e j:ℝ)

theorem rational_feature (f : ℝ →ₗ[ℚ] ℚ) (x : E → ℝ) (g : E → J → ℤ) (j : J) :
    (f (mean (integralData g) x j):ℝ) =
      mean (integralData g) (fun e => (f (x e):ℝ)) j := by
  rw [mean,mean,map_sum,Rat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold integralData
  rw [mul_comm,←zsmul_eq_mul,map_zsmul,zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,mul_comm]

def prop (f : ℝ →ₗ[ℚ] ℚ) (x : E → ℝ) (e : E) := ((f (x e)/f 1:ℚ):ℝ)

theorem rational_flow [Fintype J] {g : E → J → ℤ} (hx : x ∈ feasible (integralData g) D)
    {f : ℕ → ℝ →ₗ[ℚ] ℚ} (hf : ∀ x : ℝ, Tendsto (fun n => (f n x:ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, prop (f n) x ∈ feasible (integralData g) D ∧
      ∀ e, 0 < x e → 0 < prop (f n) x e := by
  have hu : ∀ᶠ n in atTop, ∀ e, 0 < x e → 0 < (f n (x e):ℝ) := by
    refine eventually_all.mpr fun e => ?_
    by_cases h : 0 < x e
    · exact ((hf _).eventually_const_lt h).mono fun _ hn _ => hn
    simp [h]
  filter_upwards [(hf 1).eventually_const_lt one_pos,hu,
    eventually_all.mpr (fun e => rational_nonnegative hf (hx.1.1.1 e)),
    eventually_all.mpr (fun j => rational_nonnegative hf (hx.2 j))] with n hn hu' he hj
  unfold prop; simp only [Rat.cast_div]
  refine ⟨⟨⟨⟨fun e => div_nonneg (he e) hn.le,?_⟩,?_⟩,?_⟩,fun e h => div_pos (hu' e h) hn⟩
  · rw [←sum_div,←Rat.cast_sum,←map_sum,hx.1.1.2,div_self hn.ne']
  · intro e h
    simp [hx.1.2 e h]
  · intro j
    have hh := hj j
    rw [rational_feature] at hh
    simp only [mean,div_mul_eq_mul_div,←sum_div]
    exact div_nonneg hh hn.le

end RenewableSelfRevision.Supply
